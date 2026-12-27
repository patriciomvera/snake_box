import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s37286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 9002902895471056437256) (lf 57349)) (node (lf 57727649128485) (lf 112163272900684) (lf 1071971067906097220) (lf 57727649128485)) (node (lf 57729796874311) (lf 9150503889449974857772) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960491) (lf 891797947766325260) (lf 7449960491) (lf 7449960491))) (node (node (lf 11342520453) (lf 3187075) (lf 140747018207246) (lf 11342520453)) (node (lf 1071961176664260750) (lf 6198817663272125448220) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513262256791076936) (lf 9372062977818008420398) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104933028069) (lf 138001058660388) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 1116979577060089886) (lf 891795194289618966) (lf 10134659219)) (node (lf 1107989974220161174) (lf 9150548916650155622428) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056395) (lf 109964048269376) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 108864000450630) (lf 1024123) (lf 1024123))) (node (node (lf 10551960965571011592206) (lf 864790095440904244) (lf 17180262438) (lf 10551960965571011592206)) (node (lf 8523358271) (lf 9298122870339612098590) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 9150593984532266614870) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 140754334629998) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3457359) (lf 738667307924226060) (lf 1597575)) (node (lf 11745468587) (lf 1144026466477916236) (lf 8707908152260916215888) (lf 11745468587)) (node (lf 114912455614601) (lf 7896017207143898185774) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900154029) (lf 101165472792590) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797112474035109892) (lf 734173611149213724) (lf 738671705299648532) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 774704903049543708) (lf 12282388627) (lf 12282388627)) (node (lf 14765670548) (lf 112162266251316) (lf 14765670548) (lf 14765670548)) (node (lf 69826975260727) (lf 140748494503963) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 810733704834072708) (lf 11275624488) (lf 936838887815561252) (lf 810733704834072708)) (node (lf 516157) (lf 9297915704756752678942) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 123158187999296) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 138001997414468) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15101075613) (lf 864791194952532022) (lf 1108019656671526950) (lf 15101075613)) (node (lf 17114325151) (lf 783718699374067752) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 85221278965768) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 666607516205088776) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 140749837533196) (lf 4630683653)) (node (lf 59926403915789) (lf 14362632278) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 7527136368864564609070) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538450182190) (lf 81372115238932) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 112711552966797) (lf 1008895937198424092) (lf 936830091722784788) (lf 112711552966797)) (node (lf 134702859493557) (lf 98966515908636) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108007568553951430) (lf 138550545711156) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805995245751) (lf 138004547862566) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782210711) (lf 963864884029186092) (lf 936849888569327652) (lf 118209782210711)) (node (lf 1466523) (lf 9371729702649489375262) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 123158724870216) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099197104318) (lf 1130517868967493702) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274378863047984037892) (lf 1008911880586788928) (lf 1044949469739221040) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 9371864816135868874792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 85221278351368) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 1153011673687425032) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3244399) (lf 828752500919402510) (lf 4764852231)) (node (lf 26941189349415) (lf 16643981379) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 11677581358) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880275) (lf 138001058545686) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911367) (lf 819744752982736926) (lf 82466593619990) (lf 96217938911367)) (node (lf 65424633258007) (lf 7896107269240841109532) (lf 65424633258007) (lf 65424633258007)) (node (lf 1007709) (lf 1008906378532208694) (lf 1007709) (lf 1007709)) (node (lf 141303956300021) (lf 138002668585008) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1286299) (lf 900827139535339566) (lf 8560226089090658467876) (lf 1286299)) (node (lf 8389107741) (lf 9150449838557864919070) (lf 8389107741) (lf 8389107741)) (node (lf 827459) (lf 9371954907919625748556) (lf 827459) (lf 827459)) (node (lf 1157564758855778496) (lf 1062977065811017832) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 30239724216359) (lf 109964249645128) (lf 1107994372333289542) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 7379508371979579588652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757233557544) (lf 1130537656016338952) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424565) (lf 140746615554056) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548871) (lf 3260741) (lf 9002947931467330224136) (lf 548871)) (node (lf 101716168319113) (lf 1008918477656555596) (lf 1062977062656868420) (lf 101716168319113)) (node (lf 57729259986953) (lf 1116987273641574444) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1062934733606715404) (lf 15772246187) (lf 15772246187))) (node (node (lf 900812293645844612) (lf 3416479) (lf 936826793187901454) (lf 900812293645844612)) (node (lf 35737416605737) (lf 8264852999531353325596) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206733) (lf 9150404814656219037748) (lf 15101206733) (lf 15101206733)) (node (lf 136905641205941) (lf 891802896575283236) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7748434236364146507923) (lf 1144021518340046878) (lf 7674737329858134196246) (lf 7748434236364146507923)) (node (lf 106115288719529) (lf 9150593952646429409308) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 7896125303430559924288) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 138004280049768) (lf 2056435) (lf 2056435))) (node (node (lf 10671546511) (lf 918833285130903604) (lf 17181376550) (lf 10671546511)) (node (lf 4228243487) (lf 9371954882630858309662) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 139652339056726) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162383) (lf 630578717843881992) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3342673) (lf 7674584201973245181964) (lf 1335443)) (node (lf 15772016811) (lf 117653516173379) (lf 8781713142954398154832) (lf 15772016811)) (node (lf 114362699792520) (lf 9297969756748374245422) (lf 114362699792520) (lf 114362699792520)) (node (lf 139104127393965) (lf 891797947900542990) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472331) (lf 878297595318222876) (lf 7674584206371291693076) (lf 13758472331)) (node (lf 64324987412517) (lf 9297933718055750565916) (lf 64324987412517) (lf 64324987412517)) (node (lf 16376365204) (lf 1008905279020580916) (lf 16376365204) (lf 16376365204)) (node (lf 113038991888536552793096246) (lf 16844718118) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3691241495) (lf 783720896249823267) (lf 140748494520356) (lf 3691241495)) (node (lf 417835) (lf 94568603549726) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 9298276011418640646208) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 138004279394372) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 303139) (lf 12215148598) (lf 127555697705008) (lf 303139)) (node (lf 1441187619047702576) (lf 98967321215016) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 130852286586990) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 675614713446580232) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 7674737324360576057356) (lf 11074084997)) (node (lf 95119232770189) (lf 1117010368419266646) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 105564793733166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654017663206) (lf 138001058529300) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 43432789794827) (lf 1116982328255512604) (lf 8560181044298291658772) (lf 43432789794827)) (node (lf 103915996881045) (lf 7896026204447548293148) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553853078) (lf 7527136373262611120182) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805189939383) (lf 135250333057062) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963870386419851410) (lf 1116987276527599660) (lf 140749837729828) (lf 963870386419851410)) (node (lf 2056347) (lf 98966650126366) (lf 2056347) (lf 2056347)) (node (lf 6510338129) (lf 138551887888456) (lf 6510338129) (lf 6510338129)) (node (lf 141304359002305) (lf 1071965573368102982) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 95119098552453) (lf 1116998271643877440) (lf 140751447654448) (lf 95119098552453)) (node (lf 680003) (lf 8265105207707556298792) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 85221278515208) (lf 15638257863) (lf 15638257863)) (node (lf 3309867) (lf 891787497707978760) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 8560027918612425900046) (lf 9597689991)) (node (lf 61026184060943) (lf 16913031292) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197523471) (lf 8265105211006091182126) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329300533) (lf 936833944711200790) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14026924173) (lf 900806791725080606) (lf 140747554996246) (lf 14026924173)) (node (lf 11437512784544503578662) (lf 918820091125661724) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827037) (lf 117659958689846) (lf 1827037) (lf 1827037)) (node (lf 141303956299961) (lf 138004547862576) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1286173) (lf 107214061289518) (lf 9076734923155465437220) (lf 1286173)) (node (lf 16980123837) (lf 8265060166213724373022) (lf 16980123837) (lf 16980123837)) (node (lf 942147) (lf 9298276018015710412876) (lf 942147) (lf 942147)) (node (lf 3195139) (lf 1099005862830047336) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952419553314) (lf 1008916280780783688) (lf 140751448506448) (lf 88859811120685952419553314)) (node (lf 127008023044231) (lf 9150404810258172526636) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899593) (lf 140754333794312) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 1044936277747367944) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1153049057083326472) (lf 1106053)) (node (lf 101166412497032) (lf 13690830915) (lf 140753461166148) (lf 101166412497032)) (node (lf 7047028805) (lf 123156845821996) (lf 7047028805) (lf 7047028805)) (node (lf 68726792478765) (lf 1098963530625744908) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624270987) (lf 3359103) (lf 9076734911060837531662) (lf 13624270987)) (node (lf 1466419) (lf 756690504540028956) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 105565196386356) (lf 1761491) (lf 1761491)) (node (lf 16980549813) (lf 1130531060825522212) (lf 16980549813) (lf 16980549813))) (node (node (lf 3557007381) (lf 810740302842593320) (lf 8781587010278994346006) (lf 3557007381)) (node (lf 136902151184565) (lf 139648446742556) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241755165) (lf 9371864829330008408128) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347516) (lf 134152767889524) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966841503) (lf 1008905283517022260) (lf 17180426278) (lf 14966841503)) (node (lf 12953575599) (lf 9298275992726942973982) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 138553498501216) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 639585918440816648) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3359067) (lf 76969035481100) (lf 872488965)) (node (lf 26941055131685) (lf 1335374) (lf 26941055131685) (lf 26941055131685)) (node (lf 127557309112456) (lf 819750794927980590) (lf 127557309112456) (lf 127557309112456)) (node (lf 1135037413930401964) (lf 1130531059349127182) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11610988677) (lf 819740898585133084) (lf 1044916484390125588) (lf 11610988677)) (node (lf 11363716799950764785684) (lf 783712102304301084) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 7986667543) (lf 8265105214304626065460) (lf 7986667543) (lf 7986667543)) (node (lf 140204444672231) (lf 16844881958) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 47830836371475) (lf 819749701120606252) (lf 936838887815643172) (lf 47830836371475)) (node (lf 1548459) (lf 7379481342685233922078) (lf 1548459) (lf 1548459)) (node (lf 6376054863) (lf 963880277192065096) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544902398014) (lf 138004682096708) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351843) (lf 1144014371850010678) (lf 135252279214128) (lf 1351843)) (node (lf 175926223011888) (lf 8265042157312772997160) (lf 175926223011888) (lf 175926223011888)) (node (lf 7449944167) (lf 698134917183275016) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 7305586267904576503816) (lf 3227941) (lf 3227941)))) (node (node (node (lf 738671712145571973) (lf 3211625) (lf 1153049057351761932) (lf 738671712145571973)) (node (lf 130303739076749) (lf 1144031961552699459) (lf 130303739076749) (lf 130303739076749)) (node (lf 990906280989769868) (lf 109962840309806) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654017630382) (lf 1044920335634071572) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9961593105863866925062) (lf 1144003926019784732) (lf 738672804811276310) (lf 9961593105863866925062)) (node (lf 9002857885867424759972) (lf 9371765730346996776988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 712777) (lf 9150449851752004452406) (lf 712777) (lf 712777)) (node (lf 9150697582724241866934) (lf 17181925414) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1543675913) (lf 1144008871808360492) (lf 1107975676206022692) (lf 1543675913)) (node (lf 4362575917) (lf 8264961087021922041886) (lf 4362575917) (lf 4362575917)) (node (lf 17248821471) (lf 1008918473160114252) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751841) (lf 140754334302278) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 99517413499013) (lf 1144019869408149568) (lf 1108019656671526960) (lf 99517413499013)) (node (lf 11953940561512800755778) (lf 9371954888128416448552) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1108016365787996358) (lf 936833943771676680) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3457327) (lf 1098953083654029320) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3309941) (lf 1153011674090078222) (lf 13355835527)) (node (lf 34637770711055) (lf 1135043456478969976) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 9371909855430677545006) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724936101522781798452) (lf 1107970730551590934) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1155209) (lf 86866653634590) (lf 1107967979624464406) (lf 1155209)) (node (lf 135802505339063) (lf 9371864809538799108124) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810587) (lf 9371954895824997842998) (lf 1810587) (lf 1810587)) (node (lf 136905641238713) (lf 138005084799024) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478164998020038606868) (lf 11678277678) (lf 1153049058962374692) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 963857187447881758) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 14362001486) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 140754334580840) (lf 3318163) (lf 3318163))) (node (node (lf 1384489) (lf 1117002669690388552) (lf 1108016362565845102) (lf 1384489)) (node (lf 8486466154191170060422) (lf 9298023798844391161900) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425608) (lf 738675560435449868) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522875) (lf 936823494653018120) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 828744804203675660) (lf 1597573)) (node (lf 1400875) (lf 1117004870861127756) (lf 9002947965552190685254) (lf 1400875)) (node (lf 5436416009) (lf 9372062976718496792620) (lf 5436416009) (lf 5436416009)) (node (lf 13429788191944845590604) (lf 738675560569667598) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 24740957888523) (lf 3506559) (lf 675621311187435540) (lf 24740957888523)) (node (lf 92487031301390908245950482) (lf 9297915703657241051164) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 109963242962996) (lf 14430134419) (lf 14430134419)) (node (lf 66528440377399) (lf 1130534359360454692) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 99516339626117) (lf 918826693899681832) (lf 90163175014436) (lf 99516339626117)) (node (lf 1116998273120780468) (lf 6346436652957855711262) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980386013) (lf 117660629778496) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 138005219573878) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1581215) (lf 1135006073083625524) (lf 140751447654438) (lf 1581215)) (node (lf 12819292319) (lf 8264916056523206393896) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 138555109113976) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 1152999579059339272) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 936825693676109836) (lf 1409392645)) (node (lf 26941055082509) (lf 138549404860494) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 9150404811357684154414) (lf 13758980235) (lf 13758980235)) (node (lf 69826438324303) (lf 738675560972320788) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13758734477) (lf 918823944650850332) (lf 891813891221798932) (lf 13758734477)) (node (lf 99517816152213) (lf 9297942725255005323292) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 123157382692916) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775440055) (lf 138002668584998) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118208171532435) (lf 918841537910636588) (lf 1107975676205858852) (lf 118208171532435)) (node (lf 1564843) (lf 8264925058224903012382) (lf 1564843) (lf 1564843)) (node (lf 6375989279) (lf 117661166649416) (lf 6375989279) (lf 6375989279)) (node (lf 141304358887615) (lf 138005219033156) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 29140078370853) (lf 918839882200670272) (lf 127550328700976) (lf 29140078370853)) (node (lf 12953559225) (lf 9371846801737359360040) (lf 12953559225) (lf 12953559225)) (node (lf 7986864231) (lf 738675560167014408) (lf 7986864231) (lf 7986864231)) (node (lf 3162407) (lf 828752500516749320) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 828744804337893390) (lf 2617319431)) (node (lf 1062952877763674252) (lf 1117015863829921888) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472298815628) (lf 9150503890549486485550) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7852679251) (lf 85222217793558) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 878296495940796446) (lf 7674584207470803320854) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 9150449837458353291292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 991305) (lf 8265060179407863906358) (lf 991305) (lf 991305)) (node (lf 66528440393833) (lf 16844881968) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 153933104447496) (lf 864786796906020910) (lf 8781541981979301953572) (lf 153933104447496)) (node (lf 4094074909) (lf 864777995108745246) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942032) (lf 1144026463994495052) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1157564759124410592) (lf 1130533262801600592) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8412526040113757855906) (lf 918844288233209928) (lf 114361557975108) (lf 8412526040113757855906)) (node (lf 11953940561512599404548) (lf 783720898397323308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196222757368004648) (lf 1062934733338279944) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244337) (lf 936823494652854280) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4899282953) (lf 3277175) (lf 101164599607310) (lf 4899282953)) (node (lf 130854635823274) (lf 1144050653250650179) (lf 130854635823274) (lf 130854635823274)) (node (lf 53331750412361) (lf 136351119769646) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641320629) (lf 137999715450916) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 114358739894408) (lf 10940039198) (lf 936849887629803542) (lf 114358739894408)) (node (lf 1107989974287311026) (lf 1134992876326469660) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1826971) (lf 9298276005921082507318) (lf 1826971) (lf 1826971)) (node (lf 1153058410315284664) (lf 17181138992) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684861589) (lf 1135002774548742190) (lf 114354578391078) (lf 12684861589)) (node (lf 1564735) (lf 1144001175227056158) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 16643981390) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 140754334613612) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663433) (lf 1144024267454660680) (lf 1098987168514752580) (lf 26940786663433)) (node (lf 4899528773) (lf 109962706092076) (lf 4899528773) (lf 4899528773)) (node (lf 1117020816129196200) (lf 137998104920076) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3440961) (lf 1107960283043233800) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 1153030365385375752) (lf 90117)) (node (lf 57727112224777) (lf 963882481382768716) (lf 1098992666072973380) (lf 57727112224777)) (node (lf 44535120453641) (lf 9298077842039919706156) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 936833944040112140) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004101) (lf 3219847) (lf 1071957875914293262) (lf 13490004101)) (node (lf 26941189365801) (lf 6420178592157042720796) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513262256791060552) (lf 9372080992216517935150) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16980582645) (lf 90170355908644) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013707411) (lf 1134996726899245086) (lf 936831191234412566) (lf 12013707411)) (node (lf 106115288719541) (lf 9298122869240100470812) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 9150485886046581620800) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 138001998348358) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777399830) (lf 900818892459933748) (lf 127555697704998) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 123155906297886) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 9371954913417183887446) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 140753864188020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3178833) (lf 828752500785184780) (lf 1204363)) (node (lf 11611234443) (lf 1144026463994478659) (lf 8781695128555888640080) (lf 11611234443)) (node (lf 128106595147913) (lf 8264952088618760306734) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590605) (lf 138001058480142) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121270128132100) (lf 756694358065217564) (lf 738671705970737172) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 7895981168451274506268) (lf 16308953267) (lf 16308953267)) (node (lf 134155184259220) (lf 9298077846437966217268) (lf 134155184259220) (lf 134155184259220)) (node (lf 69826975031351) (lf 140748495478820) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 1116985077504344104) (lf 1044925280483065892) (lf 1237015)) (node (lf 516147) (lf 6420241643651337650206) (lf 516147) (lf 516147)) (node (lf 14832738461) (lf 136352327729216) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131196) (lf 114359611818052) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1843393) (lf 963870386754863158) (lf 140753863868454) (lf 1843393)) (node (lf 9371810785588483047582) (lf 8264925063722461151272) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443580645) (lf 16844718107) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 7305577260705321746440) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 936825693676273676) (lf 4630814725)) (node (lf 90673421238059478307651620) (lf 14362001475) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 864786791201767470) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 137998641790996) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046286980775231620) (lf 10940022812) (lf 1044916484390289428) (lf 7527046286980775231620)) (node (lf 101716973625493) (lf 9150395794262824747036) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917328870719638) (lf 139650057355316) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310323415) (lf 130852286480422) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782145159) (lf 1008900885470511148) (lf 1044936279626416164) (lf 118209782145159)) (node (lf 2056371) (lf 7527082316872943042590) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 9150593976835685220424) (lf 14967038111) (lf 14967038111)) (node (lf 9408965512754617893054) (lf 1044943975603830854) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 12886237248) (lf 1062963868517138480) (lf 88255274414891845003001860)) (node (lf 565315) (lf 963862685006020648) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 137997836484616) (lf 6912794663) (lf 6912794663)) (node (lf 3457321) (lf 74770012225544) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 738668408778031118) (lf 2617434119)) (node (lf 26941189349391) (lf 16644595832) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232238784527) (lf 1116988373153202222) (lf 52232238784527) (lf 52232238784527)) (node (lf 9224480056519836713138) (lf 85222218039318) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206178758790) (lf 864780749256523806) (lf 101165136396310) (lf 783713206178758790)) (node (lf 65425170161703) (lf 8265042150715703230492) (lf 65425170161703) (lf 65425170161703)) (node (lf 1007711) (lf 12214452278) (lf 1007711) (lf 1007711)) (node (lf 136905775554793) (lf 127553751547952) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302683) (lf 918829992434565166) (lf 8707800041680603316260) (lf 1302683)) (node (lf 12953559221) (lf 109961766567966) (lf 12953559221) (lf 12953559221)) (node (lf 827427) (lf 136353133035596) (lf 827427) (lf 827427)) (node (lf 1157563659344150720) (lf 1130533264412213352) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 30239724199943) (lf 963880277192015907) (lf 140750777417798) (lf 30239724199943)) (node (lf 98531217821732469624815622) (lf 7527082324569524437036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 1107970729612066824) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 101164197117960) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 1153035862943596552) (lf 155659)) (node (lf 128105521160357) (lf 1008918479804039244) (lf 1071984262045827140) (lf 128105521160357)) (node (lf 5436416069) (lf 1144008871808450604) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023324234301610) (lf 1130533258238197772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 3441021) (lf 1044913185855406094) (lf 1138699)) (node (lf 11215908654132681343016) (lf 86871887822876) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101206729) (lf 9371765743541136310324) (lf 15101206729) (lf 15101206729)) (node (lf 16712114357) (lf 891802894427799588) (lf 16712114357) (lf 16712114357))) (node (node (lf 1220629) (lf 774711505823563816) (lf 8560181045397803286550) (lf 1220629)) (node (lf 136902151184567) (lf 9371954881531346681884) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389402717) (lf 112163071557696) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 129754721378412) (lf 2056427) (lf 2056427))) (node (node (lf 12819095703) (lf 918841538447507508) (lf 108856349327398) (lf 12819095703)) (node (lf 8523341871) (lf 136350046027806) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 9298276023513268551766) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 8559919828922833928200) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3162451) (lf 8560027917512914272268) (lf 1597587)) (node (lf 15771984011) (lf 117660831105102) (lf 1153051260938453072) (lf 15771984011)) (node (lf 1044949476249747592) (lf 9371756733043346669614) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598604) (lf 936833944174329870) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112710479093899) (lf 810737553593761820) (lf 81367081992212) (lf 112710479093899)) (node (lf 64324987297813) (lf 6641611578635998052380) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 12080234548) (lf 1761367) (lf 1761367)) (node (lf 140204444672243) (lf 12349300774) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5838725143) (lf 783720904101576748) (lf 101166076002340) (lf 5838725143)) (node (lf 94905178124558540946620442) (lf 9297933719155262193694) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338127) (lf 9372062987713613070400) (lf 6510338127) (lf 6510338127)) (node (lf 2089087) (lf 129752774836292) (lf 2089087) (lf 2089087))) (node (node (lf 319523) (lf 12214362166) (lf 129754720993328) (lf 319523)) (node (lf 175926223028284) (lf 8265006128515753967656) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547813) (lf 138005084799003) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 675614714117668872) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3260771) (lf 1153030365653811212) (lf 10000375941)) (node (lf 130303739125925) (lf 1135024764781297750) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 9371810776238875213870) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144045712696983726) (lf 85222083821588) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 43433863667727) (lf 1116978477548462108) (lf 1153030366190682132) (lf 43433863667727)) (node (lf 134702859460757) (lf 8264961085922410414108) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 7896071254737473241142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968363734) (lf 138005219033126) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 963870385950048390) (lf 1135001675037114412) (lf 891802890871013412) (lf 963870385950048390)) (node (lf 9224227824150015983770) (lf 7527091324072197799966) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 139651399532616) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358969569) (lf 1098987171132375110) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125905692598437) (lf 1116998268757762112) (lf 1099005860212703280) (lf 125905692598437)) (node (lf 1630403) (lf 117659019165736) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 137997836648456) (lf 16577847527) (lf 16577847527)) (node (lf 3375405) (lf 936823494652772360) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 8781388847497343172622) (lf 10134560903)) (node (lf 25841409253391) (lf 17046986878) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 117659421818926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13724936103172250681444) (lf 1044920335768289302) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1171593) (lf 900827138461597726) (lf 101165136478230) (lf 1171593)) (node (lf 11437512784544503578646) (lf 112160655638556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810643) (lf 9298122883533751631926) (lf 1810643) (lf 1810643)) (node (lf 136905775456441) (lf 130852286480432) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537050976269) (lf 963865988708352046) (lf 1153035864822644772) (lf 33537050976269)) (node (lf 12685058221) (lf 112160789856286) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 9372062994310682837068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 1108013062084804712) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 13423108168) (lf 140753059119208) (lf 88859811084653856798556166)) (node (lf 1035945575462789314) (lf 9371765739143089799212) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835899561) (lf 698136016963354636) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 1062950676256882696) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 6051171644292049518604) (lf 1138821)) (node (lf 127555698237604) (lf 13691805772) (lf 140753863868484) (lf 127555698237604)) (node (lf 4899512329) (lf 136350985551916) (lf 4899512329) (lf 4899512329)) (node (lf 68726792429645) (lf 1107970729880502284) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13624500363) (lf 3383707) (lf 1153035863346249742) (lf 13624500363)) (node (lf 3691421747) (lf 7895963154052764991516) (lf 3691421747) (lf 3691421747)) (node (lf 1990867) (lf 9371810779537410097204) (lf 1990867) (lf 1990867)) (node (lf 16443547829) (lf 1062939682415673380) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626131) (lf 819747502097350696) (lf 1153035863883120662) (lf 99516339626131)) (node (lf 136901614280873) (lf 9298275991627431346204) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389369885) (lf 963875879145553984) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675216444) (lf 138005085356148) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8191210140077751713934) (lf 12080930868) (lf 936857579513495590) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 6420241649148895789096) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 139653010145376) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 8559928836122088685576) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1044912086343532556) (lf 1409359877)) (node (lf 26941055131661) (lf 639043) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 7896026214343152943150) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 1062934733740933134) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758472325) (lf 864780749122306076) (lf 1098959680723877908) (lf 13758472325)) (node (lf 11363716799950764670996) (lf 7895990175650529263644) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 65426781003847) (lf 117659824472116) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672215) (lf 108862053597222) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47832446984211) (lf 864785697394393132) (lf 1044925280483147812) (lf 47832446984211)) (node (lf 1548443) (lf 7527055295275178770462) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 13422411848) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 134150821412932) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1400995) (lf 1144014369366499382) (lf 17181376560) (lf 1400995)) (node (lf 12953575609) (lf 109962437656616) (lf 12953575609) (lf 12953575609)) (node (lf 7986815079) (lf 698136016694919176) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 7674521149379438624776) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3228009) (lf 6051198666989325418510) (lf 1105927)) (node (lf 846771849111306380) (lf 15033720928) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062963875027697804) (lf 918829986730311726) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1144045712696983726) (lf 1062934734143586324) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961593105864873598986) (lf 1144000075715338268) (lf 738672805482364950) (lf 9961593105864873598986)) (node (lf 9002857885867424759956) (lf 7527136358968959959068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 991319) (lf 900819986267308086) (lf 991319) (lf 991319)) (node (lf 9372063017957162926262) (lf 12349300784) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 188437) (lf 810743593928343587) (lf 7674737337554715590692) (lf 188437)) (node (lf 4362575901) (lf 100066161770526) (lf 4362575901) (lf 4362575901)) (node (lf 15101305041) (lf 13690847308) (lf 15101305041) (lf 15101305041)) (node (lf 141304224751809) (lf 1044949473161969744) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125906229502117) (lf 1144019866924638272) (lf 140753863868464) (lf 125906229502117)) (node (lf 11953832472922519257092) (lf 138549740404776) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1908841) (lf 1130517864806744072) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 140746615472136) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3162487) (lf 78068547108878) (lf 13355901063)) (node (lf 61026049777679) (lf 1135043453861691459) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 123156980039726) (lf 1712209) (lf 1712209)) (node (lf 13724936103172250566708) (lf 140747891458070) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14026907785) (lf 107212987547678) (lf 140747555078166) (lf 14026907785)) (node (lf 135802102669463) (lf 1008892084881047580) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 136351656640566) (lf 1827027) (lf 1827027)) (node (lf 141303956185273) (lf 135250333057072) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10478164998020038606860) (lf 11677491246) (lf 9076870031144286797860) (lf 10478164998020038606860)) (node (lf 16980091053) (lf 10603839518) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 1117010363385823310) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 1071986464089030764) (lf 3326211) (lf 3326211))) (node (node (lf 26940786663461) (lf 1117002671837872200) (lf 140753864425588) (lf 26940786663461)) (node (lf 1035945575395639430) (lf 9371810775139363586092) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425576) (lf 1130493675819008012) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3350935) (lf 1044909887320522760) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 8707538819708075819020) (lf 1138823)) (node (lf 3154485291) (lf 1135019267223158860) (lf 1153035867104346182) (lf 3154485291)) (node (lf 57729796874249) (lf 9372080991117006307372) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429720636300764741676) (lf 85221680922638) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 42333143932939) (lf 3539327) (lf 828744804740546580) (lf 42333143932939)) (node (lf 12282405043) (lf 9371702679952213475356) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 9298059832039456702516) (lf 16309182611) (lf 16309182611)) (node (lf 69827109511255) (lf 1098968479434702884) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10537312389) (lf 918841537642201128) (lf 101166075920420) (lf 10537312389)) (node (lf 1116994424628740264) (lf 7379454321087469649950) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1810637) (lf 9150548936441364922432) (lf 1810637) (lf 1810637)) (node (lf 141304224719037) (lf 17181376667) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1843359) (lf 1144013272338382900) (lf 1099005860212703270) (lf 1843359)) (node (lf 17114325175) (lf 94569274638376) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 139654620758136) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 666607514191822856) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 1098955282677366796) (lf 2483134469)) (node (lf 59926672416805) (lf 138546787237955) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772246155) (lf 9297978763947629002798) (lf 15772246155) (lf 15772246155)) (node (lf 69826438324271) (lf 1130493676355878932) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293049477) (lf 85767142006812) (lf 1071957876316946452) (lf 95118293049477)) (node (lf 134702322573461) (lf 9371729701549977747484) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164759) (lf 9150593965840568942644) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775308983) (lf 127553751547942) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782145171) (lf 94568939372588) (lf 140748494602276) (lf 118209782145171)) (node (lf 1564827) (lf 95668115193886) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 9150548940839411433544) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106334) (lf 17181139012) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 29139809902597) (lf 105564055650368) (lf 17180426288) (lf 29139809902597)) (node (lf 141300197728441) (lf 918826688195428392) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927751) (lf 1130493675550572552) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 738665110243147784) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 1153003977508569102) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 1135030262339436640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806795) (lf 9298077843139431333934) (lf 61028331806795) (lf 61028331806795)) (node (lf 7852679219) (lf 85222217875478) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671480967) (lf 783715955963707422) (lf 8560027923010472411158) (lf 10671480967)) (node (lf 1499191) (lf 9371810766343270563868) (lf 1499191) (lf 1499191)) (node (lf 1549304248956272712) (lf 112162400469046) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121147509) (lf 108862053597232) (lf 8121147509) (lf 8121147509))) (node (node (lf 1269787) (lf 900815587817930787) (lf 9002902910864219226148) (lf 1269787)) (node (lf 8389107765) (lf 7896071241543333707806) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 117661435084876) (lf 843877) (lf 843877)) (node (lf 1157564759124410560) (lf 1071971070926241872) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8412490009117514285188) (lf 109956397858851) (lf 127555697705028) (lf 8412490009117514285188)) (node (lf 1630279) (lf 95669054717996) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 1071941932593037320) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309875) (lf 1044909887320358920) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740205152082650513412) (lf 3309943) (lf 936826793187737614) (lf 9740205152082650513412)) (node (lf 130853629149326) (lf 1144052854756982908) (lf 130853629149326) (lf 130853629149326)) (node (lf 53331750395977) (lf 138550143057966) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549875) (lf 90170355744804) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 10603749406) (lf 1062950677196406806) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1144000075715428380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 9372062982216054931510) (lf 1728715) (lf 1728715)) (node (lf 1121531563521933496) (lf 17181925424) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117414155484147122316) (lf 1144009973803499566) (lf 127550328537126) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 8265105202209998159902) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 16912449614) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 1099009161364930670) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128487) (lf 1144024264971190339) (lf 140750776483908) (lf 57727649128487)) (node (lf 57729259987013) (lf 9298059827641410191404) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020815994978472) (lf 101165472776204) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3473729) (lf 140746615717896) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 8560226073697495678984) (lf 155653)) (node (lf 57727649128457) (lf 963882476215304259) (lf 1107999865461932100) (lf 57727649128457)) (node (lf 7047028807) (lf 9371864818334892130348) (lf 7047028807) (lf 7047028807)) (node (lf 15906726091) (lf 1130517865075179532) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261111941) (lf 3375485) (lf 140749837549582) (lf 110512261111941)) (node (lf 35737416622125) (lf 711654508266242076) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 8264961099116549947444) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104933028021) (lf 137999715696676) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161191059) (lf 1144003926154002462) (lf 1044917583901917206) (lf 14161191059)) (node (lf 101717107974313) (lf 9371909845535072895004) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956932425629850) (lf 9371846814931498893376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 114361558589520) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777399822) (lf 900827139937992756) (lf 130854232637478) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 9150593953745941037086) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 136353804124246) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 140754334695542) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3211601) (lf 738667309266403340) (lf 1335435)) (node (lf 15772000427) (lf 1144026468625399884) (lf 9076843033735778336848) (lf 15772000427)) (node (lf 128107132035209) (lf 98967723868206) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590573) (lf 85221681168398) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10537246859) (lf 774708756574732316) (lf 828752501322055700) (lf 10537246859)) (node (lf 16308920467) (lf 94568469331996) (lf 16308920467) (lf 16308920467)) (node (lf 16376283284) (lf 9371864822732938641460) (lf 16376283284) (lf 16376283284)) (node (lf 113039213253971786519593046) (lf 140754334023716) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 2080563219) (lf 1134999476013858856) (lf 1071946878649942052) (lf 2080563219)) (node (lf 516123) (lf 7379472335485979164702) (lf 516123) (lf 516123)) (node (lf 16980353181) (lf 138551351017536) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 138002668585028) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123158188507292) (lf 963870381587324982) (lf 12348588080) (lf 123158188507292)) (node (lf 1581121) (lf 95668786282536) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 10402881604) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 7674512142180183867400) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 1044912086343778316) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 14362894422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 7896071250339426730030) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 101165472841748) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171471) (lf 10469531676) (lf 140747421024276) (lf 1171471)) (node (lf 134702591025317) (lf 9371756723147742019612) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951382) (lf 9372062981116543303732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310323383) (lf 134150821412902) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 819742003734659206) (lf 11544059948) (lf 1062950678135930916) (lf 819742003734659206)) (node (lf 1400987) (lf 810734799580200990) (lf 1400987) (lf 1400987)) (node (lf 17114587295) (lf 9371954905720602493000) (lf 17114587295) (lf 17114587295)) (node (lf 141304359002361) (lf 1130531063107223622) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88255274414894044026257412) (lf 12885450816) (lf 1071971067906097200) (lf 88255274414894044026257412)) (node (lf 581699) (lf 11274928168) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 101165472743432) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 101164196872200) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764917767) (lf 3342703) (lf 7305649321597894688782) (lf 4764917767)) (node (lf 26941189316623) (lf 16912769148) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806735) (lf 1135002771931119662) (lf 61028331806735) (lf 61028331806735)) (node (lf 2007157) (lf 137998776172566) (lf 2007157) (lf 2007157))) (node (node (lf 9597722761) (lf 878307491057238046) (lf 891795194289373206) (lf 9597722761)) (node (lf 65424633159703) (lf 109961632350236) (lf 65424633159703) (lf 65424633159703)) (node (lf 778267) (lf 1135007169977630774) (lf 778267) (lf 778267)) (node (lf 136905775554745) (lf 138004279394352) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269907) (lf 918841538044854318) (lf 8781587017975575740452) (lf 1269907)) (node (lf 12953559213) (lf 9298059819944828796958) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 138552156323916) (lf 843843) (lf 843843)) (node (lf 3162371) (lf 1071984265065775208) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 963880277192015939) (lf 1044949475108126800) (lf 56628540203047)) (node (lf 127008023060679) (lf 98967589650476) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915945) (lf 1130538755527983112) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408183) (lf 891813890416492552) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3342661) (lf 8707908112678497615880) (lf 548875)) (node (lf 128104447385737) (lf 13690830883) (lf 1108013059601662020) (lf 128104447385737)) (node (lf 57729796874309) (lf 117659287601196) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1071941932861472780) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 3506557) (lf 140747018371086) (lf 1006739467)) (node (lf 1369121227842879528) (lf 6420223628153316507676) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1728595) (lf 7527136372163099492404) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 1130512369127571492) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946329107) (lf 783718705078321192) (lf 1153030366324899862) (lf 1946329107)) (node (lf 136901614297257) (lf 136349911810076) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321693) (lf 9150503900445091135552) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 130854233006190) (lf 2072701) (lf 2072701))) (node (node (lf 14966579351) (lf 963869287243235380) (lf 114354578554918) (lf 14966579351)) (node (lf 8523341855) (lf 138549069316126) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 9372062999808240975958) (lf 7315726437) (lf 7315726437)) (node (lf 3244303) (lf 639585916427550728) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3293523) (lf 9002749775282748817420) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 123156241842254) (lf 1153052360450097232) (lf 8633859947400709554314)) (node (lf 127556839325832) (lf 7379517380278345973806) (lf 127556839325832) (lf 127556839325832)) (node (lf 1135037413930598572) (lf 1130517865209397262) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552835723) (lf 810733699330375708) (lf 101165002178580) (lf 112711552835723)) (node (lf 11363464594523139899412) (lf 6715398554930970476572) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 7986667591) (lf 1116991671688085556) (lf 7986667591) (lf 7986667591)) (node (lf 136905775538391) (lf 16845832230) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5838921751) (lf 878297596391964716) (lf 90164517273636) (lf 5838921751)) (node (lf 1564861) (lf 6641611579735509680158) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 9372081002112122585152) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 138004547862596) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 352291) (lf 1116992774085738550) (lf 130854232637488) (lf 352291)) (node (lf 1441187619047702576) (lf 900812289685913640) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1099008067021611172) (lf 138005219033115) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178789) (lf 828744803935240200) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 8560226075896518934540) (lf 11074117765)) (node (lf 130303739125901) (lf 1135024762163740739) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 900815588220796974) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 137998641954836) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9961448981879698046982) (lf 1116999920441557020) (lf 8560226080294565445652) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 100066027552796) (lf 134702322458773) (lf 134702322458773)) (node (lf 794711) (lf 8265006136212335362102) (lf 794711) (lf 794711)) (node (lf 9372063017957968363702) (lf 17180180507) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 963870386419851398) (lf 1135014320024813612) (lf 936838887815807012) (lf 963870386419851398)) (node (lf 1548349) (lf 819741998834958366) (lf 1548349) (lf 1548349)) (node (lf 141302345490641) (lf 9372062992111659581512) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358969537) (lf 1107994370387132486) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 99517145063557) (lf 1135012670153392192) (lf 140753058463792) (lf 99517145063557)) (node (lf 1663171) (lf 123156577386536) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 891797947497889800) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 1044909887320277000) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3228021) (lf 9002749776382260445198) (lf 13355786375)) (node (lf 61026049810471) (lf 17046683715) (lf 61026049810471) (lf 61026049810471)) (node (lf 100948774286038799349235726) (lf 9150548926545760272430) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724936103172250681396) (lf 1062934734277804054) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14026924169) (lf 918841536971112478) (lf 936831191234248726) (lf 14026924169)) (node (lf 135802102669491) (lf 9150503880653881835548) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810635) (lf 123157516910646) (lf 1810635) (lf 1810635)) (node (lf 141303956283625) (lf 138004682096688) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237020685) (lf 963865983540813870) (lf 8781695104366632828964) (lf 51129237020685)) (node (lf 12685058205) (lf 9150503881753393463326) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 9372081008709192351820) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 1130538761970434152) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120682653817520134) (lf 13422362691) (lf 140753327554668) (lf 88859811120682653817520134)) (node (lf 963880284776317062) (lf 7896071249239915102252) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108474212521) (lf 698139315498287116) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473723) (lf 140749837500424) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1152999579327774732) (lf 1204357)) (node (lf 127554691563656) (lf 1117004868713644108) (lf 8560226107782356140102) (lf 127554691563656)) (node (lf 57729259970569) (lf 138550008840236) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 140754333827084) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 1153049057485979662) (lf 7453250302387237781643)) (node (lf 7717953587) (lf 8264898035527627112476) (lf 7717953587) (lf 7717953587)) (node (lf 1728659) (lf 7527172400960118521908) (lf 1728659) (lf 1728659)) (node (lf 9298276040563618513076) (lf 1130533259848810532) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537312403) (lf 900812295390167080) (lf 1153049058022850582) (lf 10537312403)) (node (lf 136902151184553) (lf 9372062967922403770396) (lf 136902151184553) (lf 136902151184553)) (node (lf 1843421) (lf 1008911876090347584) (lf 1843421) (lf 1843421)) (node (lf 14020088513050138345532) (lf 135252279214107) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1302685) (lf 12080144436) (lf 1044949469739221030) (lf 1302685)) (node (lf 17114341567) (lf 7527046293573482151976) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 9372063005305799114848) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 8781289765007005958152) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 140746883907596) (lf 2483101701)) (node (lf 24741897609229) (lf 1597518) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 8264961095818015064110) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413527748780) (lf 1071941932995690510) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11611119757) (lf 864776894858919964) (lf 140747420860436) (lf 11611119757)) (node (lf 101716973740197) (lf 8264925057125391384604) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 9150548929844295155764) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672183) (lf 138001997414438) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447049751) (lf 864785690951942188) (lf 1071946878650023972) (lf 47832447049751)) (node (lf 2056381) (lf 783713201815928862) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1135017065582280776) (lf 6376054815) (lf 6376054815)) (node (lf 115457101795695841518534718) (lf 138005084799044) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1466531) (lf 900825489529700416) (lf 108856349327408) (lf 1466531)) (node (lf 141300197744825) (lf 9150485872852442087464) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274567) (lf 698139315229851656) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 1153003977105915912) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 828743704826249230) (lf 1006706695)) (node (lf 1062952877763674276) (lf 15033172035) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132620) (lf 8265060175009817395246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1990771) (lf 1071941933398343700) (lf 1990771) (lf 1990771))) (node (node (lf 9961593105864873598982) (lf 756694358199435294) (lf 828752501456273430) (lf 9961593105864873598982)) (node (lf 9002839869819446395028) (lf 7896071240443822080028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794697) (lf 7896107283534492270646) (lf 794697) (lf 794697)) (node (lf 9372058511608756486326) (lf 16845832240) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 188425) (lf 810743601377476654) (lf 8560181053094384680996) (lf 188425)) (node (lf 8389140541) (lf 9150404802561591132190) (lf 8389140541) (lf 8389140541)) (node (lf 17248821469) (lf 1117004865827618892) (lf 17248821469) (lf 17248821469)) (node (lf 141304224555201) (lf 1130531063778312272) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 125906229436549) (lf 1144021520621748288) (lf 140753998102576) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 6715398563727063498796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500509225) (lf 1044920334828765192) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178801) (lf 101164196954120) (lf 3178801) (lf 3178801)))) (node (node (node (lf 891795199122014343) (lf 3211639) (lf 1044913185855160334) (lf 891795199122014343)) (node (lf 91277957943850287122169870) (lf 1135043458626453624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 9150593962542034059310) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104933028083) (lf 140754333909014) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1712269) (lf 963857187447791646) (lf 101165136642070) (lf 1712269)) (node (lf 135801968418967) (lf 10469621788) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 138550679928886) (lf 1827019) (lf 1827019)) (node (lf 1153058410315284712) (lf 138005219033136) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85837127663780156267462668) (lf 13087653934) (lf 1153055656032239652) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 1116979577060179998) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 1144031961552699470) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 1099008061853302892) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 1135017068199903304) (lf 936857579513495620) (lf 22542605918217)) (node (lf 1646665) (lf 7527172396562072010796) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 85221546704908) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375425) (lf 1062924286098440200) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1153003977374351372) (lf 1204359)) (node (lf 7181033515) (lf 1135019264605519939) (lf 1153049061244076102) (lf 7181033515)) (node (lf 7047028745) (lf 6715425586424339398702) (lf 7047028745) (lf 7047028745)) (node (lf 139104127639757) (lf 85221681004558) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42333143932933) (lf 100066497421366) (lf 7674521155976508391444) (lf 42333143932933)) (node (lf 12148170899) (lf 6420241642551826022428) (lf 12148170899) (lf 12148170899)) (node (lf 16443400341) (lf 918833285265195060) (lf 16443400341) (lf 16443400341)) (node (lf 69827109511223) (lf 1107975678689460260) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12147990677) (lf 963862690173468712) (lf 90164517191716) (lf 12147990677)) (node (lf 1116998273120780456) (lf 7527028273677414498334) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2072797) (lf 9298122889031309770816) (lf 2072797) (lf 2072797)) (node (lf 141304224653533) (lf 17181925560) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1581213) (lf 1144013269854871604) (lf 140753058463782) (lf 1581213)) (node (lf 12819226783) (lf 7379481348182792060968) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 139654889193596) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 666607514862911496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 140746883989516) (lf 4630618117)) (node (lf 33538393350157) (lf 139646433083459) (lf 33538393350157) (lf 33538393350157)) (node (lf 1053954476615417994) (lf 9371765740242601426990) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826438291535) (lf 85222083575828) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112710479093893) (lf 963859940924637212) (lf 140749837598740) (lf 112710479093893)) (node (lf 103916265447589) (lf 810733700068573212) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 9371954894725486215220) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421719) (lf 138004279394342) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488007) (lf 107213927071788) (lf 101166076166180) (lf 100615985488007)) (node (lf 2056383) (lf 9150368773764572102686) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 9298122893429356281928) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106302) (lf 17181925444) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29140078338053) (lf 963875884313002048) (lf 936857579513495600) (lf 29140078338053)) (node (lf 17248559293) (lf 8265060171711282511912) (lf 17248559293) (lf 17248559293)) (node (lf 7449927719) (lf 85221278269448) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 7674584199774221926408) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543626759) (lf 3342701) (lf 738668406764765198) (lf 1543626759)) (node (lf 1062952877763625100) (lf 1144037461594194016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523139599) (lf 9371864819434403758126) (lf 44535523139599) (lf 44535523139599)) (node (lf 7986896979) (lf 137998776008726) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222791) (lf 810737553727979550) (lf 9076536757075279380502) (lf 11745222791)) (node (lf 30239992635415) (lf 7527172387765978988572) (lf 30239992635415) (lf 30239992635415)) (node (lf 778333) (lf 9298077847537477845046) (lf 778333) (lf 778333)) (node (lf 8121147497) (lf 138001997414448) (lf 8121147497) (lf 8121147497))) (node (node (lf 237595) (lf 900815593925050414) (lf 9076689887159191650340) (lf 237595)) (node (lf 4094009373) (lf 8265006123018195828766) (lf 4094009373) (lf 4094009373)) (node (lf 876645) (lf 123158993305676) (lf 876645) (lf 876645)) (node (lf 9482770506747171569856) (lf 1130534362313244752) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8412526037914533249156) (lf 109962102161480) (lf 17181376580) (lf 8412526037914533249156)) (node (lf 47834058006599) (lf 9297942734051098345516) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751456828358694338600) (lf 1130534357481406472) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375413) (lf 1071931485487235080) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11342520455) (lf 3342711) (lf 1044913185855242254) (lf 11342520455)) (node (lf 1071961176664260750) (lf 1144052852273938499) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513254010252525640) (lf 139649654702126) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 139104664576181) (lf 137999715532836) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422724115) (lf 13087522846) (lf 1107986673470193686) (lf 3422724115)) (node (lf 1107986675685277846) (lf 8265105201110486532124) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2056403) (lf 900825483825446976) (lf 2056403) (lf 2056403)) (node (lf 1153058410180968632) (lf 12349300804) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1302559) (lf 1144009971319988270) (lf 134148203610150) (lf 1302559)) (node (lf 4362592303) (lf 117658348077086) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 17046683726) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 1130537662861443182) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241161) (lf 1144024269602144328) (lf 1044949469739221060) (lf 57727112241161)) (node (lf 40136939708425) (lf 918828887218683948) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 85221546950668) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 7674737322161552801800) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 8781587002582412951560) (lf 90119)) (node (lf 10920940892388331913224) (lf 963882483530252364) (lf 140751447654468) (lf 10920940892388331913224)) (node (lf 4899528713) (lf 11543363628) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 1044920335097200652) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490266249) (lf 3391869) (lf 891790796243107854) (lf 13490266249)) (node (lf 35737416622121) (lf 7895918118056491204636) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432137) (lf 100067638165556) (lf 14027432137) (lf 14027432137)) (node (lf 16712114405) (lf 891802890870751259) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 1144001175226966046) (lf 140747555242006) (lf 12013723795)) (node (lf 136901614297269) (lf 123155772080156) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 918839882334961728) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 138002669437008) (lf 2089211) (lf 2089211))) (node (node (lf 86441664369572064459407374) (lf 918833290969448500) (lf 135252279214118) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 9298167906335885885470) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 138552827412566) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 630578717172793352) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3244369) (lf 7305649320498383061004) (lf 1597579)) (node (lf 11745452171) (lf 117658683621454) (lf 1153049061915164752) (lf 11745452171)) (node (lf 127557309112518) (lf 9150395804158429397038) (lf 127557309112518) (lf 127557309112518)) (node (lf 130307497500845) (lf 137998239301646) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11610988683) (lf 783715955829489692) (lf 7305649324896429572116) (lf 11610988683)) (node (lf 1482805) (lf 9150359765465805717532) (lf 1482805) (lf 1482805)) (node (lf 134155184259220) (lf 963869282075787316) (lf 134155184259220) (lf 134155184259220)) (node (lf 113039213253971786519593014) (lf 10402267174) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 3691175955) (lf 1144006675268616232) (lf 1098968476816818212) (lf 3691175955)) (node (lf 1007679) (lf 774706002561171486) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 139650862661696) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 127553751547972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1335331) (lf 1008906383028650038) (lf 108863999754288) (lf 1335331)) (node (lf 1441187619047702576) (lf 7527082322370501181480) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443613413) (lf 138004682096667) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 1153002877594271752) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 140746884153356) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 1117010363385823299) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 8265006131814288850990) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 101165002874900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603750411) (lf 13087506460) (lf 7674737328758622568468) (lf 25840603750411)) (node (lf 134702591025301) (lf 819740899323330588) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108003719927611542) (lf 9372080995515052818484) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310192311) (lf 138005084799014) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963857191810515078) (lf 13087637548) (lf 1107986674409717796) (lf 963857191810515078)) (node (lf 2056363) (lf 8264952079822667284510) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 136352864600136) (lf 1843297) (lf 1843297)) (node (lf 141304359002337) (lf 1062958374113345606) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517413531813) (lf 13087801408) (lf 1098992666072973360) (lf 99517413531813)) (node (lf 614467) (lf 1134999473396236328) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 138001058430984) (lf 16577798375) (lf 16577798375)) (node (lf 3260715) (lf 74771354402824) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 7674584203072756809742) (lf 4765048839)) (node (lf 61026184060967) (lf 16912449603) (lf 61026184060967) (lf 61026184060967)) (node (lf 43435743043599) (lf 1144009971320078382) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 891797948437413910) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171597) (lf 900809546275553310) (lf 1107967979624382486) (lf 1171597)) (node (lf 11437260579116744491030) (lf 9298059818845317169180) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825608356753915930) (lf 8265105215404137693238) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956300009) (lf 129752774836272) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1269899) (lf 95668451000366) (lf 9002947946860493013028) (lf 1269899)) (node (lf 12953559197) (lf 9371846796239801221150) (lf 12953559197) (lf 12953559197)) (node (lf 843811) (lf 139651667968076) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 1130534363923857512) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 963880284506996808) (lf 1062963873617641552) (lf 88858040197222780681601030)) (node (lf 118210990497927) (lf 100067101294636) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608430249) (lf 140747891343368) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424567) (lf 936849886690279432) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 9003056017858387312648) (lf 77978150488493595035746308)) (node (lf 128105521160329) (lf 13691543628) (lf 140753058463812) (lf 128105521160329)) (node (lf 44535120437257) (lf 9150548925446248644652) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 1130534357749841932) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2885787659) (lf 3539325) (lf 8560226076996030562318) (lf 2885787659)) (node (lf 1369129474381430824) (lf 7527028272577902870556) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12470512451469747699730) (lf 7896071253637961613364) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664461493) (lf 1044925283906158628) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1946329093) (lf 878297596123529256) (lf 8560226081394077073430) (lf 1946329093)) (node (lf 106115288703145) (lf 138548935098396) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369933) (lf 9298077853035035983936) (lf 8389369933) (lf 8389369933)) (node (lf 68727329366109) (lf 138004682702958) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12819095695) (lf 963869282075697204) (lf 127550328700966) (lf 12819095695)) (node (lf 12953575607) (lf 139648580960286) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 136354475212896) (lf 7852597349) (lf 7852597349)) (node (lf 3326223) (lf 639585917098639368) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3277145) (lf 1153011673955860492) (lf 1089541)) (node (lf 1417261) (lf 639011) (lf 9076897093423981297774) (lf 1417261)) (node (lf 1044949476249747592) (lf 7527091332868290822190) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1067481769849749676) (lf 1044920335231418382) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10537246853) (lf 819744752848519196) (lf 101165002260500) (lf 10537246853)) (node (lf 11363716799950764785700) (lf 7527055294175667142684) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5839052823) (lf 1135006070466002996) (lf 5839052823) (lf 5839052823)) (node (lf 136905775538359) (lf 10402431014) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 30238650327059) (lf 810742501865848876) (lf 891802890870849572) (lf 30238650327059)) (node (lf 1548467) (lf 7084333437505344225310) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 112163608428616) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902529086) (lf 130852286480452) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 417827) (lf 1135007172595253302) (lf 134152767569968) (lf 417827)) (node (lf 175926223028272) (lf 7896107275837910876200) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 17181925403) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 675614715459846152) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 1153035863212032012) (lf 11074183301)) (node (lf 130304812884133) (lf 1144031964036055126) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472298815690) (lf 7896107279136445759534) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139654017663150) (lf 891797948303196180) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 9961593097067773902854) (lf 1134996726765027356) (lf 1153035863748902932) (lf 9961593097067773902854)) (node (lf 6936804533563976614036) (lf 9150404801462079504412) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120885321) (lf 105565330604086) (lf 8120885321) (lf 8120885321)) (node (lf 9372063017957968232630) (lf 17181138982) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7896026205551422750854) (lf 1144008874291871788) (lf 1044925280483311652) (lf 7896026205551422750854)) (node (lf 4362575925) (lf 7896026205547059920926) (lf 4362575925) (lf 4362575925)) (node (lf 15101321425) (lf 9372081006510169096264) (lf 15101321425) (lf 15101321425)) (node (lf 141304358772929) (lf 140750777180230) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125906229469349) (lf 1135012667535679552) (lf 140753461166128) (lf 125906229469349)) (node (lf 1728707) (lf 9298167911833444024360) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1130512367248523272) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 1071931485487153160) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 3277173) (lf 9076536752677232869390) (lf 10134610055)) (node (lf 61026049810447) (lf 17047249022) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 9298122879135705120814) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724918087124272316468) (lf 1071941933532561430) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1712271) (lf 89620801503262) (lf 1044917583901753366) (lf 1712271)) (node (lf 105015777091735) (lf 9298077833243826683932) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056413) (lf 9150593966940080570422) (lf 2056413) (lf 2056413)) (node (lf 141303956283577) (lf 134150821412912) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10478020865789331144716) (lf 1008901984982138926) (lf 9003056033251550101540) (lf 10478020865789331144716)) (node (lf 16980091061) (lf 9371864810638310735902) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 1008923970718318670) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 140753058881640) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120685952352403462) (lf 13423370312) (lf 1099009163311087726) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 105564659515436) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835670185) (lf 698140415009931276) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506491) (lf 891787497708224520) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 6051207673089068548108) (lf 1335429)) (node (lf 127555698237576) (lf 1117004865827602499) (lf 8707800060372300988486) (lf 127555698237576)) (node (lf 7047094345) (lf 139649520484396) (lf 7047094345) (lf 7047094345)) (node (lf 68726792233005) (lf 698140415144149006) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 3441023) (lf 1153052356020912142) (lf 1155085)) (node (lf 7717969971) (lf 92369446043676) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 8265042163909842763828) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 1071946881670430756) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 900812289283219496) (lf 1153051257046138902) (lf 12147925139)) (node (lf 864792845495992488) (lf 9372080982320913285148) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101305037) (lf 12885540928) (lf 15101305037) (lf 15101305037)) (node (lf 114852565098911132447113276) (lf 135252279517302) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15100797085) (lf 1116991674574110772) (lf 1062963868517138470) (lf 15100797085)) (node (lf 12819292335) (lf 774711500119310376) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 9372081019704308629600) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 9076437670186895654920) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 101164465389580) (lf 4630585349)) (node (lf 59926403964941) (lf 136352529055822) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 100067235512366) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 1130534357884059662) (lf 1957999) (lf 1957999))) (node (node (lf 13758603405) (lf 900805692213452828) (lf 101165002424340) (lf 13758603405)) (node (lf 101716973740181) (lf 95667980976156) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 9371909858729212428340) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775440087) (lf 114359611818022) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 100615985488019) (lf 918828892922937388) (lf 1098968476816900132) (lf 100615985488019)) (node (lf 1564851) (lf 7895990176750040891422) (lf 1564851) (lf 1564851)) (node (lf 8523604047) (lf 8265105225299742343240) (lf 8523604047) (lf 8523604047)) (node (lf 141304358953199) (lf 135250333057092) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1351717) (lf 918839888039215168) (lf 114354578554928) (lf 1351717)) (node (lf 17248559295) (lf 9298059825442386935848) (lf 17248559295) (lf 17248559295)) (node (lf 7047274535) (lf 698140414741495816) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 738665108900970504) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 6051207674188580175886) (lf 1543577607)) (node (lf 1062944631225090188) (lf 15033983072) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464460) (lf 112161863598126) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986913395) (lf 738675561106538518) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480971) (lf 774708756708950046) (lf 7305649325995941199894) (lf 10671480971)) (node (lf 9002857884217955877012) (lf 105563585773596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 991329) (lf 109963377180726) (lf 991329) (lf 991329)) (node (lf 2039929) (lf 10402431024) (lf 2039929) (lf 2039929))) (node (node (lf 172041) (lf 819750800632234030) (lf 8707755005684329529380) (lf 172041)) (node (lf 4094074925) (lf 9371765731446508404766) (lf 4094074925) (lf 4094074925)) (node (lf 17248821457) (lf 1135019264605536332) (lf 17248821457) (lf 17248821457)) (node (lf 141303956119745) (lf 1062963871671484496) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 6641602578041397330052) (lf 918844280247222339) (lf 108863999754308) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 7527055302971760164908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757368004680) (lf 1130531058946473992) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211569) (lf 74771354484744) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3252619) (lf 140747018125326) (lf 1122313)) (node (lf 104465350082702) (lf 1144050655733727352) (lf 104465350082702) (lf 104465350082702)) (node (lf 53331750412365) (lf 9371954891426951331886) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712114419) (lf 90170355662884) (lf 16712114419) (lf 16712114419))) (node (node (lf 1712265) (lf 1008895937332641822) (lf 891813891356016662) (lf 1712265)) (node (lf 855785096552530070) (lf 1116978477548552220) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 2056415) (lf 139650191573046) (lf 2056415) (lf 2056415)) (node (lf 9445854497302812360888) (lf 17180262427) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312397) (lf 1116988376039227438) (lf 12348424230) (lf 10537312397)) (node (lf 9298023808193998979228) (lf 1134993975838097438) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925351) (lf 15033172046) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 1108015261108060268) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241189) (lf 1135017065582231619) (lf 1044943972181000260) (lf 57727112241189)) (node (lf 44535120453701) (lf 900814488709169196) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150634525732254580904) (lf 85221546786828) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408193) (lf 1098953083654275080) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 738667307253137420) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1135019269370642508) (lf 1153052359779008582) (lf 90068884478223274941366282)) (node (lf 128107132035271) (lf 7527082325669036064814) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 137998239137806) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217805837) (lf 136350381572163) (lf 1153003977911222292) (lf 42334217805837)) (node (lf 16308936883) (lf 7527046286976412385308) (lf 16308936883) (lf 16308936883)) (node (lf 16376365266) (lf 8265060178308352278580) (lf 16376365266) (lf 16376365266)) (node (lf 66528440148023) (lf 1130538757407031332) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147925125) (lf 1008898686447255592) (lf 891802890870767652) (lf 12147925125)) (node (lf 1116998273120764072) (lf 92369580261406) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1810589) (lf 9371909865326282195008) (lf 1810589) (lf 1810589)) (node (lf 141304224653501) (lf 108862053597252) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1843357) (lf 1144021519816441908) (lf 140753461166118) (lf 1843357)) (node (lf 17114325167) (lf 7527055300772736909352) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 9372081032898448162936) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 828743704423596040) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 1062950676525318156) (lf 2483200005)) (node (lf 59926672416781) (lf 139651063988302) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 7379562416274619760686) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 85222083657748) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552835717) (lf 963856087936163868) (lf 891794094777991188) (lf 112711552835717)) (node (lf 103916265447573) (lf 7896017197248293535772) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 136351522422836) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 129752774836262) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532423) (lf 963864889196724268) (lf 891813892295540772) (lf 118208171532423)) (node (lf 1466539) (lf 9297942726354516951070) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 9371909869724328706120) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099733975230) (lf 936857584546742342) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274414894044227608610) (lf 963875879145463872) (lf 140750776483888) (lf 88255274414894044227608610)) (node (lf 17248559289) (lf 112161460944936) (lf 17248559289) (lf 17248559289)) (node (lf 7986798663) (lf 137997836402696) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 9002749773083725561864) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 738668407435853838) (lf 2617368583)) (node (lf 1433647) (lf 16644333688) (lf 1433647) (lf 1433647)) (node (lf 61028331806791) (lf 963865983540903982) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577896691) (lf 101165472858134) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745353871) (lf 878300893987373086) (lf 1153011674626949142) (lf 11745353871)) (node (lf 65424633258023) (lf 900805692616146972) (lf 65424633258023) (lf 65424633258023)) (node (lf 761931) (lf 9371864823832450269238) (lf 761931) (lf 761931)) (node (lf 8121131113) (lf 114359611818032) (lf 8121131113) (lf 8121131113))) (node (node (lf 253979) (lf 900815587818102830) (lf 1153030367264423972) (lf 253979)) (node (lf 8389107757) (lf 105563719991326) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 9150593979034708475980) (lf 942181) (lf 942181)) (node (lf 1157564759124213952) (lf 140754334384208) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8412526040113556504708) (lf 109956397858883) (lf 936857586492899398) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 9371729710346070769708) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757367775272) (lf 1098963530357309448) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3391797) (lf 1098953083654111240) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13490004103) (lf 3449251) (lf 1062927584633159694) (lf 13490004103)) (node (lf 130854635823246) (lf 1144052856904466556) (lf 130854635823246) (lf 130854635823246)) (node (lf 1513262256791076940) (lf 9298276001523035996206) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16443662517) (lf 101166076878884) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570207763) (lf 1116982328389730334) (lf 140749837615126) (lf 5570207763)) (node (lf 1107989974287310998) (lf 117658213859356) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1728667) (lf 7896107289032050409536) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 16845832260) (lf 2056315) (lf 2056315))) (node (node (lf 10551816850382935736334) (lf 819754099167117364) (lf 135247849455654) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 9150548917749667250206) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 123159664394326) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 1108016360619688046) (lf 3211529) (lf 3211529))) (node (node (lf 26940786647049) (lf 112161125417036) (lf 1062963868517138500) (lf 26940786647049)) (node (lf 5436416071) (lf 112161729380396) (lf 5436416071) (lf 5436416071)) (node (lf 7449976939) (lf 137998105083916) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 8560181037701221892104) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p37286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc43e4849910621242b5480b907221ea3b8c0370e3e19ac3b8880aa77721a4439c88110e54ee689093b783f244c29d4d3a922814e4e9c9878310721efc0f5825f0b9244c49dac267276245929d9c6030c5d4ec6301864ca75f448402c93930efe220c40293ab22994eb61339130a7570f0c01b83d6a7531bcc8b553a78f2e1e8a9d2c22906954e8e01b871ea74306ac2e082e503d94e7e0d585c303d94e762e2864ca73709940f55399878a06ac2e181ed07c60b6c25586d0a72f097c071539591021df49c9c07b272300dc8a6538f902e4e0c0f5538d81f6052a9c5c3c50b7e12b41f153898cae1aa29c3d29710214e163f98818a70720e43df538189ea113a9bfc1ab03da4d940f582db22d2097c9bdc5cb0e6e4dec9a2537d8b961b549bdc57f0ca54de698a884ea6ef099c0f5471f8786166c1eb44c98e3e0d2a263c4c709e613229bac49109894d961729364a6e716448a65371806a00c4814536f8b7e12d41f1536d90721e0a9b5c06b01110bfe2e7806d07e10bf617e833705fd4da62d186f10bed4d9e02e808d001d4d960d59356a6c706ac13281eb26c303349afc7bd26bb21dc3c6535b802a00440a253598022051a9abc5b700c607b21f5c65f0dca1b4216cc3cb07d50b5603883ee829b0b6419782d48293053400e81488c6b06c402681d68c630404090456f8c6a15bc31847cf90ce1f3a9aac5b50bb90bc6179821285db0bc4176834aa6a70e5c17b53518202051a9a7c7f310ad0aee15d8120838306a401d824103811d7608e82d28da71c1c382875c8d9f1b3c2bc86d2a69b0e4495451c7a38e4d2e36f91c0a693226c3f8c32b10021fc29a3c2eb112e1f9e43f87e6a68b172c39b86cca687124c33153418242128a99fc81110d7220c435533d8366088c016532980b64ca299dc25f0c994ce62e183e1878a0f8299bc3c500ce0f8a437c86310dd4cd614d834aa6670ccc1a28252a66319443be532188064c82997c07b0f5f1ebc441877e8fb321dc3ec532d8bb607ac992c651109d1f5644087d4a6434c84992807aa6574c544115329878a0f84993c07b101e4c96440877ca647088413b46618b121c243308504a6430f140d587b9101e07b434f83e2a63f17142f9531d86561fd444987e8a6370df41d4531986fa0eaa98bc35307550f561e183d4a62b2204407531389e2140c228531183520702388c7010e214c3e13b864ca61b1c041ad8710a61717142f853098786164420683d4a60f1e1c3d853058c9a08841a553038b2210442ee53018d221c9297fc54507421d0297ec51b08a14bee38385410d8e1cfa97cc15f070a04a40c152f782be0e240658184a59b0df496652f58d1a19ec2c452f386be185c38a52f18a960eb4977c84110861ff2393c707072a14fc3a7873f0b960da428c87270c06002a975c53f25d54bb6382851d0d061ca2975c7070e9e4ba61ca874081431484393400b8e0a1c94393865f0b4e1622002c00b000a110c05052e7836201242d582c5041207723b5c00f0ed61da2972c60708794b7e03992dea5c71c1c355873f09e6198a970c54b0e66224441d479390fe1e4a96fc3cb097e173c1f952dd873e1d0a96dc59303814b66354855f0bb94b5e2d185f2a577002400092baa5ab0a8c1a552d38d161bea968c3cb083e17241f852cf85360be2966c35507594b2e080814a8e871c1c3a152c989221412963c22104a5217e440885e8ee31dc44384e379c6e38d428252c59072202a961c8830f5d4b061538318a57f107c95ec5c925711ede081834a8eeb1dd43db409582ce025295dc5910bba4a2c1eb482f90c620ba1f6c3cb07d94ae61e583eea55b173413c47a1a55a1e8295bc63704f911b623692b58eee1e9a959c6030c914ac60838144a55f04040a252ad912620ea955c11b022a00b2954c22104f94a9e28d84a0a54b0f2c1f952a3a52a152a950c517090a114294fc8070f0f21dc3c3529d9aba1d1c6b2481d9126207242cc87710b14a6e28b8450a5331c14393529791062012410c79710791dde3bb88208f9b22243e65295910e20f2949c80b10721ed2948c52108ad4a3e1b2926ca51b1f8443f87988e7b1c1c39e528b900a220c42852898cce0d6c38952878c0618b2942c7e110fe222a941c5cb0c914a0611082788bf7171c2f845f98bf215b42fd527f8af215fc324527d8ada15bc324527b875e223293cc0970c1a49b293bc5cb0d9949d608f84a8a4e72244442526786b2499a938c301067e0a02937c1b3036a0d2a936c22104b149ae21c8504a4d31c141b986290e51492e380924aa4cf1c0428986670e2549961bd924ca4c7493c1d552618fee1e5e44487968f8b493c1d447678ece1f1410f525f838e49761b58252a4b71fdc3efc8890fbd49661e683cf0a09495e08586650945495614d925295cf0d541a98ae6a4a708841b5834aa4a305742898170a49f221c3fb524d85260baa925c5130e251ffe3d6865191021ee2327c64f0aee19423bdc77b0ffd211e3b388470ad51f4643387d0a493124425148879112221a923c7f5248b224c3d0524391321ea642187a89123224c4485241812e096291fc32f05f148f61b58254a4770eb43bcc89111261fd21d8c52b0a5e2dd21d7c7790f390c861d88321075d48e60ae850d06a605c291bc15f0a5e0dfc0c15235886e113a919cd6308ee35e2918c37b075d) (ReplayFast.packedGroup 6 0x1c1c97f43eb8a4249a217fc06100ce41720c6c33f06720be2001c00322a60634030885684bb1244260400387d6448425486410952000c17f914d07ea44842db81ab260621444278883110220143dc825d000200f40f5902922620994072906685ff44841e5800305fe01ac25483ef0b9a459432087c110af4fec83347c1895216dc0d5805f04e607ac9b887c0897f1574321442f8ec21a0c3af43eb85fe12a436e86df228245a48b384bf0b9e0bcc1f5425d87ae12a212bc2570662097217fd0d9000612a489081ab0b6e018c0c6806d226207ec21793570f821fcc42b887d10ca0bfca014865895207ec2db83f5229a203e2c885da885f12a40018063031a01b489881fb0b6e06ac16d82e522d2173c9fd906704ca07ac3e087f310ae219495c85cf09520fd4407842ea803139c19594011069500e95c84a90b9e45a436e86a90abe176217fc3cb000612ac25882ff22d14f1603692b8a65b07ec996537380da45ae2e692b8831b12a48a9940326e64f1436b91530952450436e86df22d2459c8b582f30cbe063489053f98c0618aa9bfd38707c14dce89891530952500c86c84a922424dcc8a993c50dae4dfc8b553c58952454ca01913100064fe489081ab0952454c2da81fb26aa213c44087b903d609949e25255872e4952a01c3fb22991e763ce832b2803210c3f753ff8b1e175a9fcd37309514dfe25485b503f64cb48b2937f27f24ff63f987c08c8307ec898418d89524d148b29131035616d41e281fb04ce4cb40f5855d0f821fcc40c886507c61904255818ca7f703ac00143f38b960fca9fcc4a90b6a215c2ed532d8356099c99653f7a64a176a9fac3bf06394fc62a092dca6f34de42ed43d7878616441eb53efa4c20e9a9f5c3c527e1000e0019130a71f06ac13981eaa1530f0c1eb41ed835607b27dec1ab270a09cc9c743f38e6e1b2a0c6c72b0d9d000e7de84a9040a10740c684ab07e6454c9f591210b6e055486c8073097e45a436e93ef02ae42a496c82db255e05f40c4906726c6000c03d52d98b6e06ac0f687c10fe6215c43e92d8a7df12a42db82050f0a1fcc42b85dea6e31fcc42b842e901f12a436b86df22ce45ac32f93450d9a459439585b10c8215742ed43f38952107410283c50b6a016c1f18817101e20e444088550efa0fcc9b89166a7db05dc09043f38b1e1b7c9aa418d89523ef4102818d22824fac0aa90d900e644842db83f30f821fcc42b815721524b2c17991690dba10be981914c87e712a42db83cb040a4fb49f783f2831b12a47de85d322a610bc8a082150952081420e8baf095a45a425790d905e6052426984cd176a2ec40c686e927e714542ac53f1895e0f8a9f7c5cd224245949bbc1ab26ed4fb6254807122424fa483353eb80b244829f4c5b727354f9e03892a4a7cb16442d885daa7bf163c36c9354a7af180c39b8648a69f21543c1c8390f0601ea8b0c785269e176a25ed34f0f0912a68b093d70b920f2c25483f527ca4f7c7de44b7897a12da9f2d14d082612a29eec5c907964f729f1c3cb00e612fc1f853e18a36128a9efc06d07dd4f761fa83eea5c314b497053d7a2a64f5c25453db832a18c29ecc17d028d4f5e1fc914c8f1322043c4486190ee21829eac23f0b2e111c9dc53b78faa0a32147c1ab051d4e560238088901706240a347e991261fa419544a98952202c0368fbd00e6055486c53918bd61622405c4a900a645848a99141272201ac86c9121272a170c36b86eb0de245a48b384af2716195c172880aa72b4484034906722620994029806b21b2170c0d5820f078a12bc1f18811102e220c41c88050f7e07bc16d831b229a054c85482c722ce1c7c01e80f120514e4625491532242170c7de9391226201bc833805303f24e6c9ca87b8a73706ac0fc939aa7233ef486c939122a6448402993b700f6170c1e287850f061fcc41c88190f7e0f8c096939ea7a7197c36553d188d24f2c9c253cf8b424eca9c2c5bb08d20f822b1c3cb270912a62b18fbd22c212a49d4c3cb0b924e1621183ee90f71aa443d87c08ed31aec17e44a9a2c24ea43b444a5894a13ac254536786ca094a3c6c6bb098d1da68a985631f7a45848a0820f0ed24364890914d01e240a401e93668ed30f14032914d095e03c4814803d01d644c4833808d2242170c3b4826507c604943c68812a6cf170c03381ab078a03ac8989067011a09949b3831d033205140a480fb0956003c1f193850ee54d9e2e181ab05b60bcc0f791690f824e149c5478d90ee1e3406647698b86019c0d583c5011a09949b387730ede1da43f98839110620643df878b07c607bc09a80cca79b0f849e5c0d126ba204a9e4c4fb09ea13029e3c33f04ed4f160759066851f07ac14787d58faa1ee29e1c33104ed4f06179814a9017205c40586a8a77f0b1c18f53bd863e0c741cc82b7857e0adc1a553b98bfe186a9d7c57b0afa00b29d6c3c505ca4dbc9cf9383a706205a25bc4b70a09158e8b093af2772158a9c9c6ab0b11458e02d938a8ac7158c2ad916327264eb29dac7190eb54e4e890805927254eb62b1855b22a6016c9da85c5224245949c8807b0f0620e43df93ad03d54ed68a9805b22c64e4403d91212262158c2ad878310721efc0f5825f2769458e8b1859722994dc603d815502ae00bc9b8914121b242a40bb82c70c614ebe9dc93ae90f7)) (q (ReplayFast.packedGroup 6 0x317c09a8c30a5ff171c37193d2a5f7450c88d81fb22554bde2ad83d4a5e700f42da916724e34e1c1f151658942456627d845090ff209c40342f1911201b443f82f0a29b213c2f0c5e10ab6177a850c46508c24562745c06d07d93a1e036887e992f15140c94adf8872025222ece891d1a141211ec39724e103fe19f830081fb1dbc3df4005800601ac11e8015005e011400280fd028e052c0be82db229a03fc0cc845d2026418c82f844305fe41743b985c320d6171456f906126d241b42cd83d5100619440f782871a012b7e0f687bb13b74a5c1e94773a0ba21944ef881288bb118496c845c88c7110c1ea445d80c2118480f911d20a60234067878b26ba4a5c409816d87aa156c1f040ff847a0054035814702fa052c002887f008a03fa0b5c5a10be903fe8979065204e023416d911f227e017c13282f3019a45749ae85c122c903f6035800510fe22240014005847a00540358c97028e052c16d877302fa011c022802f0006001483490652026418c82e91671006194481481fb20bd0016230845d08c645547438e8b204e452c853911f011a0f0c8b381ab00be200c40387650f121e1c07f80fd000a03340b6816b04d609c4a004773800608f40228773005e276c834901320c6110c8b3880713bf209c23e49dba29a01ac11e8015028e05f464b8003008a1dcc023802f13b6277c5d6819515be45a403092d9203e44748509123011a459c086876510054b66030912110264d7406780d5011a09948105169a2aa447c0fd912e8ee701ac3b951658f7a07ba8a6c0810479414e80f84432239325e03583ec95c74a2c4074853a64a203a3b9c3ed22ca4532178c4170816453a11ec06b00060fb411e808903e2083c895911b20c244fc2e1805f04ca1184429423d80d6022403583ed000645a407881f102461dcc11e846120ba41a417f821303e24bcc178819b02920b6c179906f0dba12b496c42f1842607c469b84ad09a641bc6a182f106264b2c0a48c9720a606540888ae2a5e716d426b85df109e4c5426683e2847b4554832911f225e409c2db846300be0994972808d051e1ef4433837f0fb2060c1469245047a4bae3fa83aaa5d3203c2c8804125b72144944d297215149d688f912f0b6e4b94328884f101e452a8b4c1f100d60fb400192db01e245a4230914da2aa10348a5485383d61ef49ae80d1011a03c4811477383e2453442991190ee649a482982db2595214e93a84d72512214c834528985fe224c42991228ee70bfc1e2905f223240840d5886524d2023401c881905b64e343b95169a5b64a248a6840105fe448c8b4902aa4eb4ba4832905d24ea2192974c4811046194498a92e922aa219489152e9a5ca447c17f85b507c14b9602f82650b6e07aa96dd06908024192944d12f080244ca93ad32b090149a6432924ba70640a291fd23f078145a6132808d0b863ef28a6d065204e023488f912f04ca017c8a680d102024d740a587bd05b6079a8b3c4432611459620083f7229d224e2e1826511262192429c5b50bbe213c4299315104e0f8423e80612026458e2219062a2a700e43b5514da25e419488f90a7204e06ac132805f00720234068878b26ba1ef40f381eb05b615940a580fb0ed50296052802ca0a70bfc85190532142450689085c304ca224a898d27f07e541ae230845f20d53ef6068935f03d5224e40c93fd03d5222620583ff2295220616d814890ff17241f8487980ce4e6243bc5c12641219e02f93628ee3104c3b848638b6e4cb2426c5bb1f79212e02a93e8908701649cd484180ce4eb241cc3c526dd0aee08182ba906f06a496d48358e024bca419c70526011c9e39392ea9063146c93a417182ba05c20bfc15f02fd06160af81848e2f1c0438b41bf835206fa0e2c1a90389070e0d481c282e705740b9417582ba05d20b7c15d02dd0f461e183d087a70f0c1e943d987860f620c3c15f030d060e0af81828303057c0c041ef835607ba0f3c1ab03cd0f8e1e283e283d706ac0f541e9835607a2397c7030e5d1cd638187348e631c0c398472d8e061cb2400c70125111c4e380871287bf0f141ef47158e021c52399c7030e651eae40087aa8f3f20043cf47ed90861fb23f9c84310811dce3f987728f1f1fcc3c747858fe61e123edc8390fb51dbe41c876e902f20e440b481b90ce206a3e1c8670f851f8643f87e08fd722243f547c791121f1a3f7c8930fdd1f8e44987e2905b218c43c482790ee209a247c881091d1d9644087648ad721342b5482b909615aa273c83709cd1fbe41884e68fdb20d427347eb9066139a247c82b091d1f6e416848e86571fbc19547c98fda0caa3e3c7eb06550a663ed8298843f1f2410f476d8f8e087a007c76d001d1d963b2800e8edf1dbc00747738ee6003a890c5c300ce11841f050d98b9a0b62833c061270940a6033939e9107101c8b142d587960b5243ec709268507062cc81c090cb019c99c4857879a4b92050c7050141201629c92f68f831c1c974410982ca0422331c7090cc508b60d9822c8e771c1c39d473f8e0e1cfa3a0c7070e8110f61e6843c82f705840bd41df8362077a0eec1b103b907660d881d883b706c40ed460b8e16182a392c7050e491c8e38287228e431c1439043f187960fc20ebc1b103ad064e0b181928e531c1439447b986c2492a320c5cf27c512a61cd92fa87df) (q (ReplayFast.packedGroup 6 0x4dda9c2c03126ff015403d5379858a07729bbd16100f54dbe21f83d4a6bb0b0c09051238b62117c89153398b7a4dda980c20b0b4a4b6616181dca53f16f442152698b461bb42f8517380e64af28b4c43f22cf167c1ea42d58b920b528a5c5bd0062452a231c59f08c544be2dd8031225d182e21b860aa2c70a6c17d515da152456e406878500f5455e03892bca2a716f402c914b84e644c603d933103d544be22f932885ab107c16a512d8802176a812c4612049448e9bc83e0a23f017c99c511d807608e498850db8b56077286bc29b072e0bea868c49f09d21312850c049011141c61b5926ca0df02e4229506d8b4a076a835d2c310a2176a834c59f26224a4c85450658dbe4ffa831c33904b1417603693a8a0a701240eb502b808642a2429c5b710a511662db81fd03d5114e22984ed08b1409e39b9130808301041e94ae395c60bc280fc06527d5405e33a8588a02705f40d249e38cae1c7c354882d1011204e1c783c082db00f4221847d104a208c94b931502d9177e030906704d24f2a2ebc29b059d0eee151887c826308a42c440d5a5161782069c0d5000e034a07dc5770c55034616083bb063d0016068905d000600148ae80fb20ca0bfc82f813120d2175c83183f501e2404c01e84430906276c41245d7a0e24184379856789ae41b2098c3f503f6159c835813103f6170c2ef884f20e2170c328931503da07ac9c582db04be41bc39b937c8acf2194934931505b6213c83885e120c21b5c9fa41318dae1b7436f813120dd03ee82f83f5084641a483185b703f6203c428929705e203c480940d1800603442eb806108c200141fa80fb21a212bc1ef8813104e03c42b348938d16127a2b3d05308f903ee1fa806b01e2407c0308461223a414c01e916707a6159c9bf40d18bae018400283f50006448440c93fd0b8603ec13281ef08c2204c9ae80d50252175c030800507ea000c890881927fa170c07d826508c2204c9ae80d1011a224c80b40fb8bae000c00283f501f6434c89680f1224220440d5806108c20f1496c9021011a00f4092876a81f7448440881ab00c211841e2806b01e24b64810817d011a4d440a390a301f6454a449d38501a9175e00283f50006175c88f842300da278c89180f1223a414c80f847d10fe0bc22ebd15d000a0fd400185d7225e224c8a590270dae40ac850938322ae11042cb84d709062094853d29707a1415e2cb808d007a08fc051929f07a940ae002914b2056000a813c003000a457403f85d71126452c1e1912f04ca017c0d583f501e2409c046803d0886415c86b913f214e120c4128823252e1dac3c4865107aa03342ad812f03dd429e8af86f320db13346c25057a04e110c01e808d07860f4c40187890eca458c066502b87ea40940789026a04b099402f938c912744bc132805f07ea45548b4930126de4b9414786d70ca20e9442785db0b1e456c89f86dd063e0c7483682c705e6429c0a990da8baf0fd421180f100da017c2eb88930b6e415c0fd917325ca20a4328808d109e203c812489384ca017c449914f20564e36046844301a21e24411847c8baf44cc89690210b6e0bc42218807104e175c8b9847c8baf44cc178929710a216442eb53898a8e06929c2c17d110207ba9c1c5c526e316842f9536fa2d24dba82bc1fb20ad4dbe897905722a945ce036846511264a9436e85cf0b9a45ca9b1c5a30b8e1b8c2f9535f87360d2a9abd27f0da94d0e0359350a6431734952516d858e127a8b3c3c3011a110c8b3916ca5e71fbc3ca516d90060f4a8b3c7890eca033c8b1c0fb27b145760438004a2831454250512580be4502836c05f22ba450489c485390a64b9282bd2e50ca24532098d06d026241c25d6c517089d278e23292a50b9a4492449c465254a17348b64815a52e0f5a3b9c11702110bc601e91668263197c1f9400585e200140018bad1d0e04c482b905d20ca1dcc83585c5264241849b4906d0b86018c25783e3102a20b42fc86d70dd641bc17293888ee704c45d68e8720ca0bc400180f12026458c3b9413185e20014001889308c2018409890d101e2407c04689e3019e4d7440984af07bd278e046806108c20f14092812b13c60f7c408876b007a4472098c8930006118400282f12242204440c93fd25e603c496c8d310b8606ac03083c5026204d40f78265018e40843b5803d22594bce890881326ba018423090d304ca0344046901781e2405a93ac1250199224e5d68e8700060bc4449913f22be1bcc2fc489383e2083c93a846122360184449912aa4eb083c743913e975b2eb482e800520ae0bc483480031d16419403180f1202612bc9799062975b0bc400280031d1649d486d80f1175a11848aa911f225e409c8b485b7011a2ebc0958866975b436c02e8bad22d24d0c891901f0b6a02341f0881326ba033c0958d38a6870174980912125b22064094812b27fa07bc132913320424bcc89652759d160bc4002800303e24d0c230927522a94d0e86d805d03e203c49a184af26ae448c80f92f322394d5e934812925b14d0e8aa911f225e409c2db9339811a20a286dd0d708c2436a58dcbaf02562c6a996c59110c54c9613281eaa643083c830447f88fe0342980c5b70b864552414c2651f790bc617880028f1f171c37585f688ff11fc3c78828a1b7434402f90d721b6434c0fd88929863) (ReplayFast.packedGroup 6 0x372475787d584ce16f402c828d0faa07aa42dc4470b2e4f5442d94c5a58a0f627bac1f1009e01246fe8db11bda165c6fa88d984ce16f402c81eb0f764a5c9ec48a9868a059419d816711b253140d88f75005a534c454823f1c1a37d413c94d984ce25d2454c4f10a06115c1a28161067638247b982791d7e099c4b2809f1151535e03d84bd101d5356077827ca9a70ccc1a28259298a3dd446c833b04f2534aa62c8d906660d1412c833b298a09e4a6094d3925a059c0b194d181c6533aa60d4d129823822a68c239047e3a4aa67d4cf04d2099476154cf8a0613e427884ff1c36099c71b54cd82ce058c07154c586660d1412c850309e23b9ca628df691b30ccc1a282590a0613c446c8ee71bee3dd4a62c4571cf6090449b84471dad3dd66fb8ee706660d1412c850302ca13c40b381b11eea00b422b8ed703e20f2c2238597007a3b6ca6689d907aa021c4068dc10f0a5312a66c3fb07fa3b8c1068dc0a9973abc1328e249eeb05940b394ca91b33dd4199834504b2140c0b284f102ce236411d823f1be206c401684570ae6076c0f894cd1276284aa66c23f079638046fe8df5299a019c2e180ed1b6200dc1fe9130a99b16042bd930f868a0cec987513182ce058c071825f2261532e0ed81b10ae600b246cc333068a09647ba84f10a06115c46c893701de24ea49ec37f075524de0b28167126e24e4016493b927611142208dfc9277380c2238f2291b30d140b2833b02ce058c13b892d11b200b449d88d7299624da46cc163127a24e446c94cb819638942238deaa99353240f981ff1b79532673b81f91b71531ea63820103f639daa63ce8f03e63aea9cbc3450676193407782769eeb05940b38e091eea00b40d88e9304720ccc1a2825912893dd6199834504b23afc704816702c60f2c7958f47007a170c0338f751d2608e42cf81f326224e5c3d64f759d7e0f2c7a380670b863cac01e857302ce058c0ed81df03e23dd47b0820d1bb20ff403d877d272f194499281eb272e38ca7bac1f11d7e0f2c7a38f2b007a0fec2c88f75298e4b1485454c78b861efc42a92e5225a38cc0768f569eeb3cac1e58f4707f6174c0f88ebf00ce00f46ec8217058a01ec7ba877f252e1c7aa62c05b00f541ae100906b106d530e11d8946925b05940b3892d125600b2a60c23b1be120ce28e836f1065076616281d8a8e7027c0b9542388ee142404f8173284651caa5fc5a7093d52f628592630e2952ee2a186bb02821312a5cc7e70ff152de38594b58c0e1412a59c1b304ed52c62869438a95f047ca56c68b094952ae09c813f005952a6296870302ba14343f554a789221282a52c22704f951ce2849472a94719f43478588a94310c421485c9254950a61c39428904320842a540bd817a05eaa4fc4fb09ea1312a4ec39307421d82a4dc51f0ea21a0ca4cc3750e4951de2929476848b0d441428244a92f0cc41969454a92b0e7ca49c6b304ff150439f427b84fe0ce413d424584360912a12c435284952460c68278a91f1dec273548d8a7e1d2ca45c39f0e8152263bc8730a90f142c400548589320422a41c369253152061c6853b0e6551fe1ab81b9056551162d481daa693042ca2252b7858e1a5239ac7030d3a0a4c9a48730830f1cd492181868fa7031495b42758fa609d2a3ec5a903b151ee3e387e505cd1f4e3d487d2855f0a4c15754298a5a50a2a3cc6170a1e1c5aa3bc375253120d62878834a8eb0ca411882aea8e710d422454718ea251be3428724a8db1dbc2b554538a66514aa35c3810e61515e28c83730a7e1d1c1cd92990e7e1d0430f9456a8d302c4053802ca8cf071c10854658d06516aa31c4f508a91f163e28712a8c314eca15545f8752493c38a545d894613ec22a545b86e61d4428c8724a50b0d6c9428712a8b31f9c3d254578b96002a8bdc1f522f5515606e8276a8a71a6c39854518a72032c0c3544f8b520772a26c3610a26183438a544b8e320952a24c1c705a1511e24884c2a88b1994169446f886a11baa21c10b0299428610490a0a88302e412c52b5a56a11ba9abc5cb26ad50fe9218184a87b173c16c543b8c7e1ccaa1cc11102e14a1694282b08c1309640498609087950de19f8254a86b124424f543386720952a18c10b094150be30b8b0ea85b1a8c398542b870e50a634e8730a84f037c13e541ba8360562a12c4492847206c3cd54218b9e4f12a0fc5ab03b1507621e8504a8371e5c3c8541984a608943155407809e501aa0bc1230d2e0bea872c5a503b13f265e28fb181962e927d4c07307d9015e02b8fb100ce01947d44fb180ae3f240318fb080af015c02c805b21c950562cf911ca8271694a08c04903b53a1e2118e86a7ff168c9ff540f8b8607aaa06d32f2239502e037880aa81304b48145407820a0482a02c035265e4ea23e8c05900f51f262db805908b207b4149838304ea1f443e454038b6e50062c985daa7ff171437685f2a7f714fc39f53f580e245aa3c1c7830f7d4cee99d81eaa7d700dc1eb53e9811a079c9f1c0cd025e1daa3e5c593006a16dc02a877f0efa4b0c32888370386212c22c81ed05260d5c13582710fd21f2c12253d98066104c85452c1a582070a980c04f26014f4e2cf902aa797013407c53ad809e16ac16681dca753164c88e5289a5121dfa9cfc7c727371fdc1d553998b6a102401a938d8b26)))) (q (q (ReplayFast.packedGroup 6 0x3b5c20988a90b4217d42f9841f0caa3b6c30180ef00b638740468eee915316844548f73890e17d2777ce1d1dd64f441398ea691530d1419d85c50b923bac75382791db60164a668e1d011a09cc9e8477187b207c400388a91ee519562c4862b0dae195438686751dde166c3b84f738b4213c427f85f31df22a7e376849e9153300407c83450676059c0b185c510b709e407143d99dae37dc6008dc107b23b7c0e28413005e013c73d8463101a1e1403d880b80b23a9a1ecced718023704209802f000e37dc1a2833307b2013c1298e7b0b3e202c3bf929727460f54777843f0ade1c6477c480b82ca13e427f8163270a38740aa82d51da6396c40592af05e613021eccc0107b103b603d89db0efd001e0038ed7000e37dc77388a901da090473d8049009e0f666e081c582ae38fa076c4f10a06115c0038df71dce111c4548333068a0964076804f1da63dd471f82c529a62f8a076c4f10a06115c0038df71dce111c2cb88a9005e0ccc1a282591cf603b46e084470b2e0f644068775038207d475340ed9cf6058454f802f008e38fc08881c5298a1ed2003c8a906660d1412c850309e2001c70484571e56216c6ec804929823dcc0418f4722c238cc0768f5708860fdc5fa516181ee3d1c7ab83f708c22fda7b9c0071152216c6ec8f73010645aa7b9c0071152216c6ec80491d2653047958e09005e3dcca6f941522c21ec43ec94e31ec210347ab94db01da38caa71c0071152216c6ec80491d263cac70494df005e4f748b054df83e63afa8b0d4150f6a4b142318e5381ee3d5a42dc00711523cac0178e0910b63a4c02781571ca5216e0ff94150f6a4db48b08f6110b63d1c02d83fd00f545860ff94150f6a4db420a807b00b23afa42dc1ff282a1ed4962936d27ba4e142318e3305aa3d5a003c8a91802001a30dc0470941001e454800722c2186c2238dc88c37001c30d88a906660d1412c916110b645ac6e6823f29be3722a70c08d0145537e28184f107f2115c5fa485b87ea22a4003916129be03bc6d9885b1b91537e11f8333068a09649eac50309e211546e8844517fd45866d88c01808e166627884ff0941001e30d88a9005e001c9ea8e010b9a16647038205180253046f892b907ea41a46fe4c01809e055c6f645998c36001c9ea8e010b9a22a427892bf0b32013ca5392a48b33001c03b88a9005e53046f8859903fe30048b053d5800e22a49ea8deb29ba537c1fe8dfca9bf00bc02d807b0efa19446fa85c3264953760fc8df4a7ab00bc0778e03080624ea8b0d4c1262237c249dc05b1bea23660fc87d78b8644c2003c61b115200bc199834504b2001c46c87d700b624ec8b08e2f1d7607e42e1913126ef0ff4793516180b6163410284090b6a4dda49dc93b1e4e0ff442d493b8b1a081420485b522c24e123ebc93b047e140c27884570fae3c7a49dc50309e2173495c83f508ae24ec077823f0fae389249dc05510b63c9c757820504ca1164998938491b324ec46c4c018f621f64146825f299a03e246cc50309e21154199834504b208fc5ff485d87ea106c9fa8f42800f186c454802f10ba16640ff8c01000e016ca0683fd08063c8a003c077005e001c1fa80f927ea2362003c1ff0b3244743d88787047e5034003893b0145300642e81ff0b3222a401792bf1802503474dc05b00b23aca600c40711b307fc2cc911d0f6a4b1401788d91e3d217630d823f11520ccc1a282590a0613c442e8c01009e073410584571d364f52a69c16102222a7a9eac161153e2f8c82bc1111c893dd627884ff094d3a6e2238efc980308fc03b802f06660d1412c84f11cee084402c90570e523a6c7ba80770a0613c422b8c031d461bcc600866700a2047c5f1505783e2168c3788f750b8a17c474183f50b2e456c1ea4f75888e3a0a42ec23f00ee0ccc1a2825910ba53245cd485d91520ccc1a282590a0613c427f804f0b4a115c42e81d9094d217611f8eab1dfa07e4a69485b888e415a30dc345067609e430d47d7888e2ffa3ead2c30fad186e4548333068a096442d94c11eea217430d8db929921f5473b461b90ba216ca64861a97af03bc6d9461b97ae0ccc1a282591152216c7ba85ff298216640e087b110b2186c22287d929b60a341338e1b01de3ada5ebc85d06660d1412c88a910b63dd4a60802f1be236c42cc81ff26221eb43288df500b24ce242ec333068a0964454885b1eea530442e8df117ae07cc6fa4bd78b3217fc01793110f6221643ec861b127603b4a6d8dea90bb13c428188a908ae0ccc1a2825910b63dd42ff94c110ba2f5c2cc81c10f6221643ec93d50c3624eca6d80ed1c49536e134828c97af3a0c22380811729217642e8e83088e2f5c1338e7690bb07cc42e84471d5d21760f98599008e17fc0178161153e186c42e8775038a044471e4f75a982140c2788e0d1d2e3dd422b8f2f088e2e540f98ec2a9a7111c5ca4f758b3238340f881c10f6a4b147ba54d181c638da7bace0d005e3cbc46cc44707b1216e4548333068a0964281816109e20124027845710b63cbc7068ddb1caa111c11f8a9f11b207340888be291b32e540fc8ec290b713c428184571152013c0248333068a096442d8f751bfa36c46f685971bea07e446c4f7582ce058c11f8f75088e53445eb4f75847e3724757826703f22e4a42dc049005e07c47ba823f10b6) (ReplayFast.packedGroup 6 0x59c0b285a10c5e16042c1802d03520214199816102c6122c02b83c10349015e27f84f9098200bc0b2816102c6082ca6781a5028e0e9402b807b0efe1e0496187d905160a5c2fe93271c0117f611c8e971c32452c73b42979c263cdca628e9c83d3001c2b785a10c5e15dc34185f083533dbc6ed8db1000e16840428345067606a4316856f0aee07a46de82790b7a53346d9808d00be0a5c41481f1299207646e2429788d24afc6e640a3a60e028a0f4cdc91bbe166c6ed8345067636f413c94cd1b66017c14b81e91b890a5e6de8db9299244743ff933883d3082c7b941a99b92168427884ff0352371410581d92602129a0d4cddb0b4236e4a6f940d087e18bc2fe8db90b3e08e40d483c31bb636841a2815b02c20cec0b18dbd04f2532413385bd282a2c8c54e87ad0f62026c32888470fb20a2c3b381e9052e0dfc1a9939ea9bf36e42d785c91b7a53246e6826700ce50543ff81eaa81b0ccc278940d282a07c46e285f30de61bc4392540d8b3e08e401e87b10f6a1e1c96294e107aa36cc16a83f91b993dbe00386031ede537ca0654e7806a00c46f854df8b424ecc31685c5066613e419d84f10c92121c2f887450e4a1b8c39f54c583fe5052a06c0071ede07340428e071baa3c9c01894e5298a3a3c2cf94df281a016475d54df87ea0ff48b58f42a98b3754a6285a92766539475d848700b245ac03d8f430efa03bc2e193978ca2210c7174f6f800e073404283450666094ca6f93971c0e5394a62803129ce172c9eb8f6ea9cf16a40d8860309f20cec1a084ff1ed64c9c7a183cb0b9a45ac2c486490cc61cfc38c84870c554c9e02d9327110553960fc8ebaa9c717143245397800e180c2e29396a9bf07340038333068a094c0b38165036213c427f8dd525124afc6e685c50b5213e427f94db0be6537c6f184c1095a2912a6fc6eb1b89536e1058dc4a98b0fd48b587d11b9a45861fc8dc88fa3104c2038f1e839b1f440e683f522d610748b047d58faa37442068dc88fab105420d8f22839b1f4404281cd298a10546fe8f2f29a608147418e2504724ea43ea94daa98b07340428db11bb636e411c820127521ec43ec94db29a636ca8b0cdcd07f637220e6c7d1010a0d1419d94c51bb637241fd8dcd29a636cc13e826922c2059c0b281b1079600b40278db502c20732a62c16702ca06c40428205082a102478f83cb005a5314a69c3450676059c0b1885aa98b013c7258f2f068a058419d827d1c4a09a40e6cba5156e07340888c24a983097ca6653eb9e3e4e6474153af9be238049ccc05b27314de603388628bbf023423485dea56f172c9eb4eef8e7e1922739c20127511f463e88dc9010a08147398dfd1dde1782944c02d009e1282777c031040a21549b6807b00b23aba739c0070dae1b7c36e84f109fe3bf47998f3b1ce63cda3e8c085000e3bbc36b86df0dba4a2410287d0a51313c427f8dc51bbe379c6f18e738b4e197c38c92b709411f4600380851dde1b7401b928927d6200c94b931510a24f949bc87d11ce63acc26993ae9eff3b0c2e58ec89ce739cc2e685cf1efd4de604280071dde4fac94b885127ca1b742d785b526f14a2601b859125114ebe02d83e29ddf3bbc102859127d64a5c42893e52606053c9aa85af26f316dc7598e739d924b7c73993d722db05547374e7382aa39ca777cdb11dde45860fd8dbc9ddf3bbc2db8dbc9ddf00f42c892db0bb9202e07b842687b305940b084f109fe45b4090414f8b661b742ee4085810a053c77183d9101637021ecc08507b2053c77180491c7f39ec0fb8ea6901707f47534085829e3b8c042880b1b822b7620a8ed690f315dc317480b9dae103407b8ede810b053c77183d91dde00bc6fb850302c213c44058049008e03dc76b8e7b1c7e3b7c22882f1088620343ba81c302222a3c0428adc9017053c77183d91dde00bc6e0880b10f201ea777c5911dad21e63bf9297005e42a476b480783a2094a1ecc16502ce201c016857302ce0594403802d07963b6c1ec814f1dc63b5c1fd80f71b82016c2c88df7007a13c427f90a9101a1e1403d81f1040621e47698e7b12334de4253487983e2080c76992d91cf5201e1ec8ed7029e3b8c6fb8345066606c41298807082a03dc6e048079dc606c473d8ea703ee058407b8215122a242c451809f090e24621ecc007068a0594199816707b200b40d885750b06094c45443d99dbe053c7718df70a0613c41e58ed708a23b6c206844313b210ac1788807104e110c20680eb08fa118470e414f8a060594278816707b2053c01688791dbe11446fb8ed70886284a43ccdf702ce05941ec814f005a3b5c01e83cb1db616042c28655000e16841a2833307f23bbc1298e7b0c5e167c21f83d51006194498a80f71b82220c7798ed30dd617cc0f888791d4d3bbe8b08eef0be5458676984f109fe1bc424f4eef84163b4a454c50309e21dc6228862e829f37dc0d88e7b00760ccc1a282530b060f6432a80070b421dc4317843f26260fd40d88e7b083e3b5c76d859f029e200c1ea477183620ccc1a282530b061684278862d0be21a0c39286f31da5053e75380670b8605940b19315203e4e2c1f18e5b1de612ac0a782f31da519560b28167275d0f6600385a11bee0d141998019002e3b5c1ec81f1180237042098771115219542bb862f04a6013c0e246559b82)) (q (ReplayFast.packedGroup 6 0x1061a2833b02ce058c02b885b00ae07646e88085008207e475b404187a6001c3018085039a015c0208e9d0b8a19340ec8dd11e7e016c0d48345067609dc3eb8eb687a7015c02081d91e7e37441fe8f2283b30f4c0d481d9010a010425f84750bbe110c1f08e008bbf3c7c02d84611c4a236475744bf87a6010425f8e010806021402b893b01f112fe1e981d9087e02140e6805700823a7400384431e3e100c25f93cf1e5e44bc0fc8eae897f07642218333068a094c0d8816502c2059c57a8a35005a013c0e88e4b022232aa1e9c1d91b62110c6e441d9800e02140e6805700823a7428184f103b236c41e98db908a2372425f93cf0b8a06c40b28167142600b40e488471b8912fe6e683f7007a059c0b18ddb08be16ec2ef8f0d1b66209441180e3252e217c12f84bf07a90f4e1a280570676059c0b183d310b7216c07c43d386660d140db8253010a001c0e6805700820f4c74e41d980820764201840f1e3d0766042804103b23804a6e805b010a06a46fe807b0efe4a5c1ea855b26520f86230893b1bd5076604281cd00ae010474e80070a060d1419984f1006207640db81ff08c6094c2288f1f279e44bc79741d9810a015c0e680411d3a001c2818345066613e427884ff03b2094c22e94c9225e3a5c1e9d313279d07660ec808500ae07340208e9d0a0613c422883d307c21e061058f0087c3059c0b281b102c20f845ca8a8f123600b402781d11c9e04445d343e183f23aca1e9c031010a016c1f0881110324a5c3c2807b03f20f4c75743e180ae02140e680411d3a001c02d80310f02276c7a58eef10ca0f8497b8eae9ddf13e419d845f08c23dbc30185c527061bcc3758eee9edf140c1a284f9067613c427f816702c609e4a684f4ba602016c406878500f607e459149db80b600c44ed81f91d553c3622f847c93b703b477e478180b607c41058eab2242170c8988e2083b300c40428057000e07340208e9d0b42140c278822f04723dbc3bf877d0f024a5c98a88271ee611449e781d903e2082c4ed8f0083b33c3423e845f1e023c7c0ec871f1e953c367978f0d0e3e07647bd4f738a0613e427884ff08ba016ca648e772242170c8988e1893b744bc11780310a0613c422893cf13b63cba7b7c0411d360214018804100f607e475983c51ee611f4411931507c216ec7b74f73878a117c7b7c085047208bc0e6805700823a74003850309e211449e78f2f1ede3a5c78693011ca93dbe018816115d6026408683d3100628343b24e9d9c0e37547a98f430062100c02d8e9d1e4e276c3bf94e500f53a762218f2688c7103c23194c49c2319d433147718826106479145fd84a615ba020c3cb02ca13c427f8167008206c49444041800e17f4020860300ae16842818345066613c41298770808301046de8057010a0d1419d82791bb6099c6efcdd11b62140c27884511b92110c62b48478b420d0427f86032706162437886eb0cc501062fe8085008207e4a648eab26022c8a020c08500ae17f42e480070b420f2c281834502ca0ccc2788167008237d402c884708a206a46fe807b0efe1df494b865126723834301862f0c56094c0d8871f005a162470881c90cea4e0a6d0c07b26624ce2423c04100ae380c2078dfc808317f49ee808500ae17f42e480070b420f2c281834502ca0ccc278834109fe059c22880410c0618bc3158253036200b42c481c9270619d433186e70e49010601883cb02ca059c42381b1005a013c6d0805900f61dfc3be92970ca24ce47ad8f2f1caa110c0204da1908e059c0b283cb036200b40278b2382ae38f2423c031108e3adc7578e77282a118e9498462908f00c402c807b0efe1df4961865126723a5ca0a8f2e8ecf3adc7578e77088608e45fa45fd80ae07340428e071baa3d4c75d8f2700b207e40188443081e01ec3bf877d252e19441ea855b108607aca608e2e80af02140e680571baa3dbca6994e51c0e38bc7b28f271d760154209914a83d305940b0804f26b9015e7b78085000e0d14199833b0b42015c12985fd1b62376c6e4876703d2373413c83f90bbe53346d947678caa013c2cc45fd8bfa021407783451ede0cec13e88470b92533c4b0876703f22e92423c08501de0d147b7833b04fa059c0b2833300ae094c0d880070b4213c427f81e90ece211c94449619bea3b0c75985df1c35211ea67890f12d207e47618eb308d2386a3b3cf6f01de02141a2833b04fa059c0b2833300ae094c0d881c9005a533c4ba41e9836205940b383cb083e07a22fec16702ca0ccc1a2805704a606c400385a107ea1f441e585c903d300b40e485f4835300c401b8dfc80af3dbc1a2833b29aa17f40f494cd1ede06a424380850ece533c02b476783e207e4a6485f921ca0c447554057835207a47b7848709124afca668767000e1684042816502ce1f444b0895d173a00b410883150bf6015a3b3c16509fe059c0d887d112c200b402792a68bfb07a40b08163091206920f4c1e909e213fc24f41e981de07a214bce971d1216ec99441e9800e16843178577035202140f481f103f217cc3788eaa83d30d147b7833b04fa02140f4828ba99e2e920f4c1e9083e3dbc19d84f9000e15bc38c874102ce05942d0862f0b02160c01685770afe13c427f85ef05161b3497f84c305e6084402794a685173dbc19d81e9083e0fd4003856f0e32) (q (ReplayFast.packedGroup 6 0x115475f806d00e237647198f2b006e3b9c13281f910a601ec7b0877d0b4a172432881eb0b823ddc78586eb041617ca22acddf17b601b422a4bdb800e382402681b102ca059c01683cb08ab3cac1fb8f468267001c0738e08800f37ac75f8bdb1bb2001c0fc8ee6800f379c5ed8dd91bc638cc23980971be23d84003803100b201ec3be93150ca21dfc0d5850309e2025c22a816102c601c40378f471cda3c2c1e285c320520f8c105813502662c74540809b0ed537c65ed8dd90062016403d877f252e0bc47954de79d26379c7954deb97b6377e6ef8dd89bcf2f6c6ec803108c63b9a5edcde31c66025c5ed4de3812e378c6ec8de708c23d1c03680069bcf3afc06284730a0613c404b8455068a0ccc0b0833b04b23b9c13b82651562314c04f8bd89bc70314239809700ee03e26efc40f1e55079e13985bd08ca3ef2097c1ab0f1219440f581e7019a159409787649b8b07d420d85b7271936d606e80409b6314ec0c24bdb80d2001a5ebc07129992176201885c8fab1f54a6b8f22974f3b7c7ad93391d6d2e8628983610e292e5676f845f1db52b8e1a98a8f900a27fe92383aa93b73b8c2048eda92d324b44b3c46508c23d224b2c7f7074d258e289871492771f3c3fd492d8a0613e427884ff1c5638dc22f8e2891b3236475382051d7523660fc81fd1dc520a629d946124864be23ecd3af1c0d0a366e0828d1b660ccc1a287d904b203bc6d88dd9047e4f5240bd3d700151f6640b8041051a36cc038806f1b62370400887d911b208e441494db1b711f662d08dbd1b820d1419d81f11b8a211c6ed827904ce1f642e386eb0be5211e00f80210b8a211a46cc81700820a346d98dbd1b82014c48c8ddb0b8a236248cc267276e4ce246cc60301ba193240bc041051a36cc0388dcd1b7a170c6d88dc11baa07ec40b8dd108022b8c6e44817851a2f5a3eccdb71b7a373427c833b068213fc6f18301099612d4147c2e518650a366d88dc1008200446de8265051e205c6ea81fb25ca1ef43ec892d1bb220a414648179b82010440b8dcd00e60cec062834504ee36f4132828f1b8a36dc6d880110666246441488d904a64c040a98db491b341b446c4919851e37040208dbd04ca0cec062834504ee36c4008833304b23764836823f11b353245c9428f9b8236f4132833b018a0d1413b8db10666236440b8dcd051e37046de8265067603141a282771232107c6ef4919851e168440b8dcd0b92010403985f10b9213e427f82d91bce1b9c262428f83e201046e08dbd04ca36c402980110666058427881631baa085410b85b725ca1ef43ec8919125a37642d4828f051a0e9411781a503be12242ab82c50e4a15ba49bc5cd276124b611f828c92372c640658b96905308bc4144919818a03e246cc2591bb208fc5ed4817902e36f2414c239288a36e240bcdc10082004427884ff102e07c4a6481fb1baa37142d293011231205e062804106760d1413b8dc10b8636c40468053264a20a43df8469102e376c8b0938b1bc6193c39b8de691531acc260486582ca058401994e726ba37b242fc1531c79208e021859f10465052412c5570e49010604280f70081208e94983d48cab3c7c22f8f2e8bbf15cc2c0862e87c3381c11c8e8e83b320946fe408587c202120e6c50309f213c427f8e0104721172042c3450bbe07340428007067609dc32a81d9299e0bfc3b388231ce61ed496282f12995208e71782651d751d9e73b82651c310bfe301939c83b3195419d834504ee0ccc2ef825302c2076449588a7013e4c4c4b141d9839a021432a833b068a09dc17f83330bbe094c020850302ca13c40b384510ece07641fa802d1046531c42f82391d061034747485f81022e4a411c50309f213c427f8823257a21923b3c1cd010a195419d834504ee0bfc19985df04a60104281816509f213c427f816708a20764016885f298e1d9c211886590ca3aca3b3d4c70a0613e427884ff257a1d9c432c1f308b9217e04180811739195619d834504ee0bfc2ef81cd008202147008df51bd637c40f982650ca9216e3a287248cab0f2c0b281671046195401692b9010e2432411c50309e21144041808117422e7423a8b9e85ff177c0e68041010a0d140b2833b02ce208c1f0827705fe37d46f58df103e611841328ba112ce020401642ff86760d141f082770a06208c19985df04a60734020808509e2217c228885b0886219417f823901062fd217fce7705fe38642e18461011a09949e6486582ca059c016893713fe08e42308e1890bf0fdc42dce831c4a3abc11c846104ca2f62412c2391d05208e2c08333068a177c12980070ae622a22efc1cd008202140038503068a059419d84f102ce06c402484510caa00b40ec83e104ee177c41193b1299d208e4b2896908861f5e2308e248bbf37d46f584bf88c209944b443e181d601020ecc3cb008202147008f1f088603ac1e58eb3068a0cec13b8e2904ca25920e6c04102ca059c0e68f3f079607640d880490059076675b8e03008202141a283330676094c001823903e603ac13b8e2b04ca2e4c040892c839b3adc020808509e213fc0e681d903f607cc7a980031e0a0f4e98092e7094d07667018041010a001c2e1806702ce058c0718e2b011a4c9441487bb08d24b0c7ad86030c9a171432a8f5300924ea400141cd868a0cec02bc0eb04ed) (ReplayFast.packedGroup 6 0xbc026807b1d2e1f2c7b7429783d236a402c809707a6001c0ad816102ce0a5c22680c301d2094471a8e97006a1f2c03d429783d23d241e9850309f213c427f8f5b224a039c71b41e98b6e01641e9800702c2059c133933910c624643de87bf0aba1644117886126da190c03d802f0186113432a8f2283b3073403b83d3000e05840b38eb31d86016c9cc8e770b52217c128804d042e077c06182c5089a3b1475b858f224507361e9804100a607640f48297039a37d4018807b26da21546dc41cd87a607340f481d9052e11740d485b70082014c1e9807b0efa4db4328885508b21784133880f1dad1786020806f22d9117602080531dc6381c75d8f65006236820f4c1cd01de001c3018041039a01bc0ec83d308ba36d40f48f431d7639ac4208dd91ed507a60ec81cd08ba010402983d303d21efc9b681a900f507a61e981d9039a36d40038603008201bc9d88dd903d23acc73393651e9907a602081cd00de014c0f4445d90ba3d4c2048f3e83d30f4c0f480310bc2117475d8e6b10823daa2f0c5af081201ec3be936d262a21542f0880f1102396473488771ce1220641c8f3683d3381c6f78df51c26102442041cd83b207340f48f428fb3210c3ec800a908713e419d834109fe198c38c873e83d338a476d83d31c0207a49c2877d0ca24b9475941cd800e07342d481d9108606a403b804100ea16d4204805307a6058c03d877d0ca24c541f184ab1236220470d491b881216d4020805307a601ec3be931507c612ac9b688550ca21dfc94b833b068a09dc03b807502c6419c48d8ea711032204814491b87a6102400384f906764b944b086030c9a193c6ec8f7f0e7e4f7c76287190c563abc21f88658b220f52421c04100a60f4c7718e071c5e00c422e807b0efa194475d85c310851f6630187370c9507361a2833b04ee073403b8214852f11747a181e9882a3c7a0e6d4e7266607641e9816303d2219414b845d039a38a448d8b9288bb10249bb429787a60764a7381e910ca140c27c807701f24ccc020805302c213c427f807b0efa4c5414b8a8d0fb2276c22e4a8d951a2e4c5ce848b090e0d745d19423173d1f66a7388652666010402981630fb2501411c891b1c5d276e70c90671d2d0a5ea738b97052e08e43ec486593b63b6c70e8ee31dd616c41f0c469265107a60ec94e72666010402983d3000e180c0f489db1dc63b5c03d85910efe4a5c1ea864d087e15b49d941e983b20f4c99981630fb22e6c58f82391f9238620ecc077008207a410a833b00e20d1413b805307a6001c49b81d91d7639dc7538df507c23aba0ecc04100a607647758f651d2e383479783e1882a50120ecd4e726660104029828b0f7e4db403d8e0304e62e4c43281d9082a0f82432cadd1dc50a2e2de933903d609cc70e41e986760104038834504ee01cc029801100ee0f4c003828b042e24dc0f48eeb1dae3a9c70e8ee31bee10548a541e987a607a44328e351c5e386c9968e2490cb21943be936d0ca221546dc884b253e3d926dccebb1d864f9475741e99b72105473181e902a2392a701ce2f082a38926fec07101f136e673581e902a23942432c07b270a2192145c28b1dc637dc02080711c3a3a9c02983d315ba452c6dc8eea8517010419d8071068a09dc1e98db90515379e95187149b730cec0208071068a09dc49b800691b3173432643d3800e379c46c8de707a607c41468dc11baa217c1008db89be325847534deb860e05226f3cde703e2168442f8041002207741e9828d1bd60b149808f749bd73aac0fc8ed290bf013442f4de787a630026efc5a118631bcc2f94c01a9923a9c73d81f51b812f6e363830092cf259c75d81f51d1d259e0fe82031ced217e2d4825103b50f4e1e9806b01090f4e42f804707a607c44b3808900d201b407b8f051da638847558f0107fe377a4b3c07f0109217e1e98e5f02a63912423c0e50081132e6188b3487a713c427f84cb010a01ac72c8e5b03f607cc73583d31cad132e60084ca8f1f05940b385810b0600b2265cbdb01ee07c4042806900da379c265812309f213fc26183d910be07cc00244cb908e16840368069099601fc3c7408581ee03c404244cb89f2048c27f84cb06760d1413b8edf1c3a3b6c7538eeb1de6259c13984b518bd379ea638e3f1dc52f6e0f885a917b607726ecc5cb0c992f6e16192e71ee911561fa90a8800f001c795413381ea115a003cee717b604cc0298ebf08aa376401b81f91bd63d1c2e18de7000e3d5c09180ef00e937ae7738ebf08aa37640fc803717b604cc02980071eae01c40398e331cda099403d877d01ea04bc0468e089bcf39b40378e331bc71e0c4214bdb88aa104c6ec4455800e394a099c0071eae011607a8040800f11547498f2b0b3e010c23984f10a06113c0998e33000e38240228dd9081e01545ed915c808b0d14199816102ce011412a80c297b7115474981f51d7d12fe2cf8043265e4c4222ac0071c1205940b381b1009a3afc22a8bdb005a3cac1e58f4700ce170c77384bf01ca376401b81f9226112fe0038e0902ce01340b28bdb1dce06c401683cb1e8e3afc1a2833b1c6609dc25f4bdb97b639b46f18ee697b72f6c7a384551d7e048c0998e331bbe3b9a6f1cbdb1e8e115475f806f00d638cc6ec81f92249377e1a2833b018a1184132807504ee01fc6264bdb80a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1046fe83d302d60764020931300a6007c0108007039a1684700803100f61df43288eb326723d2430185c508b907660e681d9006200cc0f494e71bda4c046fd41e983b200d401b81e91d051176324862b052e16220f4c007005e076401b816b07a605840b38251018607a4757912501ce38920d4c035006e05840b381a91d0611342ae41d980b600bc1e9800702c2059c22e87cb03b2113407480c3045e094403d877d262a276c25f8e2520ce3cba0ecc7cb08ba05ac1e980e70b760f6c994892d12d2076475b47cb839a1714003860308ba1ed61a2833b0c9a1ebe0738276852f180c19984f1052d11760208007039a11743d7806f0b8a180c02d83d300f61df498a86510c9a192412f940f1cb220e476487371d9d1ebe2e28603261d178604693e288bb016c1e9807b0efa19440b5845d00b601ec3be93150ca2010403785bb07c6178499c84af1cb1178602d807b0efa4c5402085bb07c601bc3288ec3281239ba2ddc5bb0b863b0a22ec3db1be2533ca0743d787aa4a4c988416b805e05aa0e2c43f08b905ae76983d9038900be0b58ed7082605ac2f08edb0022010401781cd07a6001c75383d71dd6454c0738e1c87af17240088041002e00642d0860307ad1786008804102d6005c00c8007039a16841e9805b0bc23a9c77594d3109a38721f0c0e7008105ae3d7816b0022010400b8019000e07342d083d30bc200447578eb307fa00bc76194d30b760f8470d47af82d600440e683d3000e01643e887af29a6533c3da877d0ca24ce40f585c31e911ed6017807a8f5f00440208017003216842f0c6030b8a0f5e2c483d70c06005c00c833309e2192414bc8171085076602c807b0efa194498a9339174e44847a4416b802201040e68077000e07640b580590b920134025802f000e0f4c3b882970bc238e403d84bf0efe1df411792970ca2459c99c843f279e39522f0c77100b200bc1e9807b0efe1df494b865126724f6402683d3000e156c2cf81eb1d2e097c00b80190b420ccc27886030b12192c3ec83d78c5602fc316429782ae392a0ecc0110082012c591416b8b920044020804d0b42059427c84ff02c6107c968816b0be20844375830d028a13120e6c1d9083a07640e68f27081e03d47a941d987a607647718f27006e3aec2f08f4307ae170c02c807b052e4e5c3be43d783b23aec02c81cd1e4e00dc03b83d3000e0f5c03d8e8f0efe16a442f825103be4a5c10b82c50e3e3da22f0c1d91d7601640e68ee31e4e00dc1e9800702c2059c2f0801100e20f5c717807b1d1e1dfc3be8251252e194406193250ecf10fc97b45e1879607640e6816502ce178474786558362013401645e183b23aec1e980591e4e00dc03d877f252e167c85443d79e4e167c01b83d302c2059c03d84bf0efe08bc94b936f018507660e68077000e0f5c2f081d9039a001c32a87670faa07342f0865507a63abc3d7805900f63b5ca6787b48ecf001c0f4809707a6056c0b081670022014c03880c304a23a0c03d8da51d5e1f2c71246558bc207640e683d3000e0d140b0833b02ce1954008805300e209dc3eb844d126e030c117825100f612fc73d87670f691f5e76f87d71d6d19562f081d9039a001c32a87d5902a3adc02c87d4902b0d1419d893701d209da3eac5b70fa91f5e715878310951f561e98007068a0cec49b913104ed19562c885e103b20f2c0e683d30caa3a9c76f80590faa012c0e247d5800e11341e9816502c2059c01680c3036208bc25f8e7a8cab1ebca67865500aa01ec3dac77d26da194442a84591b71195670d865500b2218a3d7c077018a195407485b11d6e01643ea46558a0613e427884ff1c6e03a47ad45e1839a1784025865507a61ebc03d805916451ebe0e685e1009a005c32a81d907a64db442a87af0f6a01646e247b5a6da21543bf929707960f4c0038eaf1b72180c2e6871f101e3b142d985a71d92197c2c447af9d0639dc2c886438b6e176a2f0c65503b20f2c0e683d3000e05940b38643087e1ebc3da807b0efe1df494b86510bc24c247418eaf0362212c01680711c491ed60b2816700a6016401681b11ced1ebe0e686550c860f4c3d7843f07a61dfc9b6929710aa4c24a018eae8c87076432a81cd07a605840b380c3045e190c41b87b526da1ebe03d805900aa039c70d4643800e059c0b080c304a20f4c73d8e7700b216dc03d877d26da194442a884b08b2203c3214655839a01dc00383d7805e00dc01a803307ad190e712825f17ad0f5e7418e4b0b52217c12881df0586085a0ecc1cd07a6001c0ec83d7005e00dc01993eb1c9616a412881df05863bf21ebc6550c860f4c00387af00b601ec3bf929707ae10fc43281e887af0f4c02d807b0efe4b0c94b800702c2059c061822f04a220dc1eb8e828f5f0f4c003816102ce3cfc22680e9018638a4117825100aa3a2403d87af106d19561e986550efe01ec02d805501ce38a232ad29707ae0f4c78f85b52652039c3eb4643800e180c05880b3009a012c1e986430efe3a6c03d464387a6001c96188151c963a0c2c981c30c5e0aac2d38f328bc310fc2268edf26123b5a22ec22f018507a62268f2283b307341e981d900b216dc0f48edb1dd6213470e845d265200dc76b455d84a2030a22ec0e917290a5e02c8011005e44c20f4c1d900b2073404b83d302b607a46d482970022) (ReplayFast.packedGroup 6 0x396e289836102e249ec3dc4e59956a078454a4113822604640164e578a724be272ad24702fd394e28d844e9ca30dfc4ff878e8ebb0db43ae4e4fa48e0612725c36b067e0ae41294e3f8fea38f692288051aed38e619f8331068a04c271bc33f06620b4271ac29f0cc538ce16882d31c5f013c0ed4e2b94a6295c2c44e29853e19e49714e258d664fc2710c29d00591bde34486f69c3b0dac929926f053e16225d3c51b174e127a13ac805071209d270dc52302f5386642f82d69c2f199416b4db98d8a36e2070c0e104f508b621b84390459384e1cf87070d8a1afc098d26f02620d2a706c37f06f62d42701c37d1c05382693083209c0f071c10a4e0386f630d2700c29f069537be1b58dee9bfb27fc97c4dfba48e0e9a6fbc023029501a603484ca9beb10c4213806d254937c60e882569bdf09546f6c2b50695376e434866e9bab18dc6e8c54507421d0a6e2c11d02f5370632385889b7b0ad412d4db98d7e16226dbc493093d36d6112860a9b670dec9314da98ef60eaa6d2c7b91a6f042c33284a4992f0dfc0c24c4d8c8a182a616c39906952f5e09a853503052e9e27d844e973f04742524b9d8d720be25cbc29b12d12e5615c825a8d731abc35c85889727088412a416d87ee05b259ac70325c111f61fd847c83cf017c0f34b2386aa52f258dc35728e92b7603093d0951b16d48964853881a214a145c58f051507662ce81d888c700d423149db86b250e24b4c36b2891034637780d08fb7010c834448f80be4c9214cc3c90fb5087e1e4848e835f06bc14c41ad835a087a3b6c1ad0ed921961ae8864908f14ec4234841870e21022f0c3610bc12586021916692bf019ca07495b88264e8a49bc35f28f124b60fd92e492371494a4c490f841a504a440c38d248a224429d884703061a5c09184c490cb1444a3948618a224fbca39485d8a220eac9309472909b046c0bd484b8a762214447924511221dec0c2948104d24b32423c38d0e61210e1b085130f2e221c0b893490f712106299942c907314cc1c0869b29120c8240bc53f07361cfa40ac15521d91f6634584a28faf0dac0b080b524aa13bc0bd47d5825248da3e5c8910e661cbc27282df0fd11ed619c832d04a91e3e29a812b03051e0e06281848f030e5c13b47718a8a0e8439f4767a5de152a36cc36b286e0b4232ac36b0626071ca1b94488bc3144c0b945bb8c5202822ccc5390e7e1cec1bc8637256a06122aec6b12725132e1d08c9688fb16d401b859108fa4d542699271215111f601b92da830314e4236818088b3016422c445da52e4f4a20fc41f08ba08140fe907288bb41f40fc9074883f3e347c781fb1f250f6626c84d709a634da1ebc16502ce19521a0c603051b1734324428b8b661b642ee41d98556070a0e2d3f703d505ae3418724805f01bc0714007800e0d1419d802f051637040b58db3038a37440ec83d71b9a17246e4840b1b7a09dc1328341051a31321a0c4652762376a146c02f051637040b58db31b7a099419d834504ee0f5c6e683cb03b20a3400381650682059c0b1841f07b206c442f820b005a01cc1f38db705ee132a1ecc02f05160f5c6e6833b02d60d1413b8dc11b6636f4132841f0b320f4c0b183d900e60f9c6db8b350256317a1ecc33b068a09dc01883d90421107e14684f109fe012c25043d7851600bc0e28dd102d636cc6e083d307fe44946de41d9805e0a2c0e28dd11baa105c0ec42d58b22104443141c5851607120b5c02f02d60a2e1458069108d0a2e145808500da03dc14bc2971e7e102c78f429787f20ffc791428b87a602141a284f9067613fc0b1806d00fe01ac03e827709862e7458d8e5b1cb2099470b41cd8b3e07320f4c0b90c5507661468dc91b820f4c6de80e710a636ca0e6c04307ad071601780f5051906a62e180670ca24cea0b5c0e7051903b6078821081d3010c2cf9310806305940b3890d121e00b2017c02f0fa207340178031008201cc00385a10b920fd42f884f909fe03a437584c505b103a62098efc806300bc07a8770805f05ac0178007039a16841e9834502ca0cec0b38031035203a41e585c9083e0b5413b85f1126e533c4ae802d00a601cc07a833b068a09dca67895b12be0d0403d877f0efa19443c480ed051637d470d8e591d9e178437982f7185903b628184f909e213fc7068ec31c6e4fa473740e9800e07340178031035207640b585a107a63c7c07480410042007c029807b0efe1df494b86511d664ce47a486030b8a19242c4864d052e097c315876703d503a61e9800702c2059c22680e9018638a41288055038a3a22018c1d901da00c400381cd03d21e0442f41e981da0764759805902d600c400381cd07a63a2401a807b0efa194499c8f490c0617143da41c5806a01ec3bf929702c2059c25f81c522cd03b601880e701da016402a8e1a81db0cec1e5802f068a09dc0b5816702ca03b401681b10f1e00c40e685c907a619340f440ed80620734003802f02d60f4c1a281610676059c029807104ee11740f4885f04a2082c061843f1dfa00dc076445d8b924ec20f4c45d03d23c8c5d380370f0511760b081671d2e3cbc01a84bf00f608bc3bf80c3252e45a20f4c16102ce07a411780c3087e117499c87bd0f7e209c9b6847d00f6119401b8e2488bb39dc757803522b6459a0f4c9191cee12fc757403180ee)) (q (ReplayFast.packedGroup 6 0xba4272942a8deb1a5c37a546d84c20b9a330c5cf0cc1518e764869d28c31e94a2ec7e71d9d516610d83570f8d3b3e1498ecea893048c11e544582160ac2747c397071a14ec9a98e8f05f1090e3e687c70552090aa21d2870c064faa938cd9124e230422ddc3730b75382670489daa87f0dcc33a8724a8770dcc1a55439861a0be2048c09108793d961d0870702c649bc7b29298a86f1acc9ba4f658c3e3d92a19c60d04ad4a3694689da8f3b0a4c3ce532786b2044499389daa85b19346e85423a4f21fda026c04d0e454dbe1c8836526dd506e1c09402a5270e34949541785460be2a09c3972501456e1c0915a8937126c331514b873a15f42c186492295503e2be85830c91503692288910fa550262f78430a80b0d3c9f442e985260ba2928d2510f72042c9d454039ed6276a9fbc1b104254fc618583c082d714740b54f019e02364a9eac75327a902fe0e480bf04ad3c067808c72a7d715b43255347825a4d1a174c7030d3a0ba29c2d3850fe94fa61c083aa81fb0f1407e53e386f60e0467853df8aba405e2909016a7bb085ca71827aa7b3197c36653d78a3a1c929eac3150781405e31186810e413ace1cd8eb28143148405087250c3a188c80b53d1871e0c241e053cd8b9216229dbc6830e414ece3a28ed69eef0e647bb51538f0209ec19f915281fb019c07e895ea75f17bc10b539f872e0c249cf87a91132211ca4086970c6e52429cfc309071a14ec6d88183018a048c9cf8780a753199492453a5871e1d3435a923ea7470e14922817f018a09da9cfc33f26a54d769ae933aa68f0e1c351934710814e761bf83a6a733094c9c1c5a927054e5e2d281dca7270a8c9c6c67710f94e169228db0a70701240ee5377a48a2244741833f0fa54dbe1109279112a1e8c3e94efd82223bf29aec79f111e499a999d33324c94d2634386771b814cee28989daa66752e41d353318fee3b0a93cc3610a261e5c44392788fa70e343e9532f8f2a276a996c04702412f5e1c28bd6a4f3178493c8714a6531e5c0b853278f324c963f082aca63f00740904135826a14d4175945903054c3e2d18694a61309bc3f452ff87220f0297bd28d05614b9e44683af13b54b9634385888e2f144c1b087170bc1013612c8255009a436a7c9c20103fe3fa2339d3a710c919b67c987f48abf19cc2af866ca5c30d441214dc18c8a370296dc36f1f6e1ca2968c2d3009e0b42964d2431d914afe29d838d03054ae61b786910a3a1ca26d8c38d1b614ac608f92a6a547146c22b84fb094d453632883f522994a7e2bc85f2a5270eac9238ec8a51313cc0c952718c2e3572055c22701562b7a8bdc665288545b623091bea2d318dc062827aa2cf15fc2bb86d0a2c31244953413d827a4d4a8aec5a70c59046608c81d583aa05328adce930e65454e39b82f8a29706cc13c5133a6a601bc13d51318a821d0a897d481071a14eca1f512d84063f52892c2cf1fb6076a891c29b0d122e7288ec70b27493d2624882e18a36127a13ec5770c5908664488f490e060e140af9245112236c417080c50fd2086413e507f827a04dc016507d8a364922170c3870a76211c17081829c031c24700485b86de1a1442d50758a364b22839c6850e8a246a834c521014218747b2506786a20eb23aec6910eb93b4e1cc8ed294172824505802c9f7b1a2c28f8fbca0bf221438a4e838a760e3492288911d053f6e16785ab05a53f261cc82f8985b0a6c6164fbd823a49227dbc2d10b5238ca7d3d07f0482417a7c9c891108d07961c083ac83c707940f1946c85d30e0c44887e305d21fa27c7c74d1dad3e362a181929eff1ad417d4711a49e1c427bdd24f0f713dde2a1814103253dd62e786cc9ee70e0c1c58cf08e2f1e7c38b4f6f89fa13bc2504f0b8b8a3c2a7b5d26107553d5e7ab913322f63f6a7abcf5703fa080c88c4f6980d64ac27b2c7050ee20fbc2a285cb1d353d86a1983c09eb73f848c081f522753c7e1b582b51e3d3d5e7db81f71f853d4e2bd85810c913d361b5868f0c4a1c8a747c69702463a3a7a5c20503f2460a7a4c63729013d1e1b092508cf3125c35686791c693d0e1f78dd10dd21d8a744c38d0a763a24a404f3fa02208047e04edb871a3b6a79bcfd31fc207ec8084f3385360bda034c06b00d13cbe1f394469dd7025c7754f2b9fc242d40a890f29cef0d842898e769e4f054c7d34717911e1c5a78fc24b06953c3698f85f31e17171c3a14f058b8e1b32780c63f1aed3bf61b0941b24a13bce15c834a9ddf1f8c3ca4eeb875e1782773c29b1dc71ad417c4edf80d6052a76dc22104ee4a0406286371b62490ca404e1d873e387276bc6b50ee13b4e35d814105f53b3e09482ea9b8b147c6e24ec98a764be2762c50f088a1c52757c29b1cda3aba761c37b0755385e0858e168e5f042c3974ebf8a36517275dc22504a93ade1aa87129d671b1c3a1472f812e05ba174c2e90e5d3abe14d9255072e1c2c5ce4ea7838e095a70ec6470c8a387274ec689039e05324b2c24506a21f344b24e9ba4b2002a74bc53728753a4e6d4889a9d1f211c744d24303053a0e4239417030539ee0da8e208fa752043e98db09cef1c5493d85e09ce313a4a314e6f8e1608941a54e6d86d6074c34482d09cd7174c10b4e1b8182386a734c60d0cca1b62733c2910fd10ba6194826d05d1398e0b2829d24a5) (q (ReplayFast.packedGroup 6 0x166c37190028e1f123ca7087870f79158e2b1921b081647ea371c41323f5166e1fc84071ff5158e1ed83ff0e1d0f4637386eb2366477437191f307a23fb44ad880d0f0a00dc4179189084b01640fc807a87a31b9c37591b3105e1bac37186e723e647742cd85c7084a47a4078904108860f4440193151d2644848f1806d0ac544868c48f618b864cda749c4ab1d0e478c8c4912101d64212212c1330b8e10942fa882f0dce1bac8ee81f1041a45243ed82392ad120be37586e723ba171c1fa956c9013477c1fc91d88e1f481c1fc921a83774fbc91c4133aade17a40998d010dc617a42f581bb17665564aad41bb837652bc37186eb0b4a053408e86e70b4217a42f593b71ec2171c8ee8355029a042c4048ae50e1e3b0c9308f468e1f1c3c66b86bb1a7120261fc841323c63fb403680888e1f1c3c40486b509a2335a404c4d11a951c3e25585710d2e1cac1c085330daa51ac14d889b1cda0b443bd955f0752478c14483f917f113963cb8f4683771b8c27685e90376326437386eb0b424774205841323da47a4ab58fed01e6328426dc51b08ad06ee37386e30dd617a42d285a10bd604cc9db8f612ade2ecc68091f309da0d6c34b91dd23da1c3c272914903761c7c404882f09b655c466b86b51a960e042998e9328d5136e34b86d72ace136ca71c52d29c651aaab8c37b06b613346a0819f28062b92ab7c6e70dd617a48ee85c72adb0fe42098fed278a478aab5c4471fda47a4ab4c0f320815266a4c8cb8aabf0cb4197864105ed3d862f486e31a9213542688d912aae361a099c5a10bd21b8c37381331ec1555628a849e9ec355546a49555034613546c84133aabe16842d285e90dd61b8c3738f612aaa04ccab481a324e104ce276851b0266394aab4c4a5021613b4ab491dd2ad613962398e5308161392ab5c50b0a9620f43cb8f4709aa067457255698a5a14a426a95679a961acc69c44ed89f613b424f55658a2a127cab1c4f30ab13fae7f591ab03fe4512ab0c0f108a5557e2d086eb0dce47b27b0c3651ec1557605c8256aab713545e6555989a2145424f84911795555e28a9434a703122428b93810ab155561b48722aaa71d5439255518a2a49226dec36b067e36f29d3cf47274e060aaa7c9db274e1e3a9a3c293268d4e169c28320aa9b14b41aa83810a9636a4422554b8ea6520aaa4c6852a454f7e3a293b70ee218749ef54798ea651e239ec39f0e79551e2e482d8aa8b178c213460b8c3a182aaa1c6230d1a1ca2aa0c34f07554ad606592b4aa7f1d2425454b186b205c2773c3071dcd11f602d847c973f1a2c5cf485383f6214a5f8c35317e11a061b98680989b08a46264e9787163a5a0ecc03f03b1126e1ac94b0854b0a9424d553d868a001c306833304b11f260fe87c88f970e1c3e5412f80ba04ba39ac3870e69278e36d89e290ef019c43b4de78a16379aa99c3532a6554ee10081f32329212e1be884a987b0e041be837b187954e626b84cd181d54de1af8712aa6b0d740b94bf186ba2fc2a99cf6b02e554c67ec81f522f154be93d8834aa5b0dfc3c752419086178419f9240aa570a7c33f8662aa530dfc98b5527907a152a1f8c07307e11e863d0854aaa4b135c26a8d4caa470dbc39454e3a9c62262a90c52d28d5547e19b832d05a15476296838125e121f614f887caa3707cc0ff8fcaaa2306c4a8855198a4a1ca2a8bc1fd1d5154561c08b3497e30d845f854fb802a0a7408b91249b8b0db46e24773892a1dcaa76c29f29f530b60b18c2c90bb0d7442e4f4b9e9653b2a89c35302e554460d9825483cb0d540f2550f905a1aa2a86c60d000d542e2d185a505a1542634e86a31a35541e9239066aa0b0e043e2486186ba0a244304fe986de528c3944f4b9e963fa40fd8fc49fd33d2c7f455038a42113aa80c1b104212f5e5eb89bc816702cc0164773853a1dcaa7fc5a9282153a616194e8a9fb1a4c1684aef8a1614342848aeea9f719fc43e4d3b89ae133426a8d3aa9f31284166849ea9ef0cb43a154f587361afca0b54f3888e2fd2727c35507552aa61a9835106aa2aa23d0c7a1030537b61bf8e4e857b0af46f6535f8e0e0a6c9af54f189ae13545da54ef867e0cc416b54eda2ee3f540fe91a8a9d70d441aa894aa9d30b142524d0f8a16142468754e7a48a4be2a72c36d02c238869378e210695538e3f9854aa9bf14bc2a547c586aa1f12a6ec52f06fe152c3d08184a9b727fc0c24c3986f630e240ac8151fb1535e26684d71a3537de00d8df68fa722449228221072e1f4a173c38902be0b9a972c67725c951f6432926120cd41a61d09068a76f14749db543387121e3a31ad47d0c6a114a4b1c3610f2e221c2f08963012e50caa6ac51113b50b9e92287e30fd205fc13582e6a9a712444405273a4e61c52a22c665288953461499458a99f0e14a3054cd8b424a1aa65c5ab0d295326186818d0f013a761898e9ca98f147c2504ed787423b5ca49814aa6670dec99954c5836a00a400f814706011a0631286810e4541a60b1870724de41a209ac3850269530628e849ea97b48ec4204e1b86e2386a9d1c129274521360fe91808177147c1b880bb109952e62a19374a6ef0e5c9bb5499979a06e460854898d76051a9f8c38f27e151e61b4816aa8eb09cc8c05473869e0ac237ac6650de950ae1aa871489cb110469742e99122) (ReplayFast.packedGroup 6 0x3d1a79ac0870be51c5e38b8e650b0b16042bd85730b0a38aa763c5510aaa4962524c4d7099a29224f9c3610f2e221c76285e08e2f11cc38b89e9946a11dc50949e79cca27a428983cb079e3b1c765854b0a4e14a429689e713fa130435984d713e53b2e41e8da58f2e221c6d28f469d8f39944f4847313c211dc38b89d89d6b49ec5d04e65879e145473284a11cd719940858e5a9ccb0f3caaa4e53812e39da726cf3b1e7a153c92c4717879a0f3c28d849f1ca61144332860d012e1c5a718c3cb0832101c8fa4de589f6394a43cc6f10d2901ee2b6887880ab015420d807a95bb023456e41c1847200ec22281c1260e53826f1c4431045378623d84791aa5377651688f7019625ba6e7c60327d618aa6d0cd8f179a17546a04a8da53251dc28c81a492bf146499b495b86c2498c5d046618cc23b5248ccedd095a3bd2330c1fb1d591766033865727164cfc337459182d2069225ec1fd0b6e12f223ed0a710a11096102951682db0d1c19e870704ee193a030c06108c205b21a4c7050e0e1d62162c4ef09fa129a146c7050e0e0efc2ab875e8517013c96c4001910600049d68f6e829f34cc31f8d4a81fb06ac07e40d581aa102c1fc8f4081ab3c841ff8f24806707ec02f891880032a340f8828d000236fc758803308fa3ad2019c3cb082a1c2c280834909ee13bc0d880331d9619842d58ec712b61b7c06a4033882a16440a78851252e1092000ca8d0066372c0198a8d1b860a34145884f0ca207c40008dcf00ce4ce46ee895f04be0b142e58de5262a0fec9c542c58e161c1c32940018bb200cc546828d0516213c32885b703e23684000955304be372c95d81ea800300cc5468ddd1bd22a3473580331b8607c4145884f0ca24ce400082c51b42214494b86ef1bc21c7c6e54da180662a346d0828c858b39ac16288829b4310446e5488389de13f424f48778e121c1c7ba45d9951a39ac019828d0dae0b1436f8de085172a34019828b1b950b16384870511050a2e5468033051a16dc1458de103e21b7c981428b851a16dc73581f10e121c141629569299500ce0198651109e1eec94b828d1cd607c443b93550bb20a2c36f8f348bb316dc2ec48778e121c1416294cb0dde3cf4212c591051710549d5403380b20a340f8803307ea10542048ed926723c849be8f3080df3d747a093f51c5900ce1468e6b03e21c243828033058a532c3778f3d006e3682019c1f11cd60a346f1828b10aa4db443b805903e239ac1468de310aa4db44279315267224b42db81ed05b6116412f8f311c4e10949b28e6500de554c7908f6109564b2c03d80331c991096798870b0e0e456479c428ba6aa07c402c93390b6e07b416d845904be177436b8e3105163d1401b84250efe4a5c9d54f458e121c1c79c92771e6138c6383864f1ef9378e2db80591db200dc2c88da11de2378c36f85dc9bc700dc9a74da18b221c2438282c529961b5c854928b224112f62ed84bd0849220e16294ca8efb1c1c327428d8efa3684735820b151a375c75e80591dca07c43858347067a1c1c7948037051a09dc71886530b5e378a146c0ef05191e1640c878508491df66d08e6b04162a346eb8ebd00b23b940f8877c90ef00dc212428d9b4239ac1058a8d1bae3af402c8ee503e20a343becf6726721efc9b6807b006e3ca2146ce6b041636844418ebd0e161c1c146820b1dca2a340f88f4510ee492c3be487784163b9454681f10b961df67b68f450b86375c7aa80590e0e3ca42158037084a21dc3be8d4d0ca24c540f686a31ec13686735820b151a36829bec70b068e0cf438385cd27ea09dc3294da19e52104c6eb48839cd60c341058ebd151a375c77281f11e5200dc4418413084a0f2c5468dd700b207c4385870903621dfc3be92970ca24ce47b385cd0b12162c9d548839bae3ca401b8ebd1dca3d149f78da10b8600dc02c8707084a1df4328931503d63d8412f84ab26fa220c7b64da19d7a01647728da11ecd492e38487070d961b3425582db1dfd3c3e34d8f849dff492c7b04e6b9cd63bfa781c5c9042d39ae5468217151a371c7358f0307fa3ab41a3833d0362169476a93cd0bce171413c8f0f29b3099c62853cd9daa3ab438583470e120cf42c493cd04f2536478753cd8e0e3d4a735c70b0e1206c41e58e6b1e1216949e64e6b951a39aaab4c6d7260516362c685d8aab30b947305471a8e2372c2038f20a8e30fe42098dce951b5564546820928e23c0c1fd8efeaacf104420b8f24a8e35564546820903e203dc3858347067a1c1c07880eb04ee55a4a389566aad3103478355679d6237fc7928e271e6202340f3555f982631e41428d22aab7556c200840d1e41556e7a083fb1e495566104820d1e11554e385870728e12a36104820d151a3c22a57cd411a6611dc6974a8d81d608245468ed50ca23ab44968e22a8e317343294a8d909e082410681f1151a3c228acc5cb0ca52a36546870b0e0e3bfc9f2828d1e1d2a3638287071e063bfc8ac85910dae2a347838f1d0aae1d629f7cf451e520ff46eb53558b22163c79a47ff8b8607cc24787ff01d14cde1b49552a3e707ec03381c4a313017c0fd8265038945662c883fb26a944862db85dc9d27456425341c58b6e071270ec37f069e0a4c1d382e70fe920be3838e1c8f7b0dbc28c94708f0f0dac9298e6f0c991b8e03593948b37)))) (q (q (ReplayFast.packedGroup 6 0x28d24ecc38f13b1286618192ce94270e54ab54a01a10251d48e749ef87224a024a6d22f2342099c8e84947816a094a2c0c1290f4115ce085817089b71d243e04019928e068c52b88c70a1a0064239819d09b651e42b9883d0f2e0d740b8810b24c515ce00c847303463c8c52b44db8a1a16042b9862d1432253426d8797107a135c2a588cd0a5a22a453f44db90ca54d450f809709b5231e0ce88c693b30c0c8b14939871a1e3a2efc50b2a6d15ee1df91a8879b4bec500820103e6460a013c36927a9006600c83cd25fa3d041e580f1085100660d18a57004e2764013857b0ae624e42fa8939004e15ec2b98019062a17c200cc0190bbe479a49cc5810ae618bc00c80270796485c8ff922107f627ba00ccecb004e183476389ef0346295c2b98019142624e4abd4ecb804e15ec2b98ec728f217c249cc9470476000c95c81de804f15cc1e580192afe24e421580270006021c0ed40278b0215cc317957f1e8a009c8ac957f10423b2ca6191c49d9745641e58939085655fc4a38241047640e48de80e51d9641ea8acc5810ae618bcabf83bf23cd3d161e589390b0215cc317957f07ea20847639217245247fc910859f23864de48cb49398b0215cc317957f12723d1476395810de6479a7a2d57f12720f2c214890f000616042b9862f0ea6009a49cc3cb1e8a10a2013c019004e51dc91580c322b224e482755818b0215cc3178ec7245555fe0d189e914ad24e61208938aa630004001823b1dc13d4e1a38f52aa37000ca8d95309f9b07fc0f982011f9955f688d912b03f23ee2500d17703ee46a24f0c0df1eed27664ec8a0108f627824ecc47708f22762479c8f308ee23b26fdcdfb2a5955ee1e5847b238246dc1fd91bc90270d8c409502f847640baabcd13b2aef45c40fd9128aaeb0e1c59a55739ff655cc8015273a4e65202a38c3cd28e155ce1fd901094d3231c50c8a689d8f3b1c53440e983521eb40745571816a05eaab7c0f504a551be3a485ba9ea7000412a4f3586de51ba410c5810af6192479a85851042121c4f748218e2e295c79a8f530a1a03bc2c0857b0c9a0e7c2399323146a284c4a3852b10422192ab6c35d047e05ca7a9c8c70b0215ec32480218e2e295c45483cb079e065452485410042130279ac71714ae15ec2b983cb1ea622a479a8f40aad70da43a483c09e6b10a479a8426805700ac00c83cf11260482a38c52328e1008638b8a5711520f2c0158021079e292426186c7028955a61a78ec2aaab0dd40b55553a48e24f2a97c30d05f922a64548a45899a29129f8c74d27e1545e1d281a4a9c30f742354a7588ee152a466c8cd143229d2a65c3a12925468e295852f11e545d68ba91d303e6468aa63c3892a9d4a16942888f064636a213ac21b019609d2a38c0b708a1506e05b8dc4a49f493c49e4937927a493c49b53ef8a4602dc0bd53eb869e39429e6c3cf298d4eae1ba817aa6ab0e7c94048138606204a99fc3551ca14cde05a8dc4a2a70d8c8a9530786de0b4a7bfc29b07363dfa96cc2930d3e04d295dc69d03c2461a945d137224e07e47df527b879a18a405c9290a4c70f3c930c51d0941492e9308170a2b3481c223904ea2a70a6c18182d2a14f0d547614fff871e0bda7bac313038e05327b6c1230d2e131a773c39b1dcd202e09192368fa314fc9f947178e2e1f444054f4f86b2506a405c80b0af615cc1e585f10be6122c7a74f678a3214fc3a385589e9f021c2144f458ae615ec79a47178b0a29a438b819f118d202e1e58f41101610b27a0c58513dd3cee29e84c09d8f284c30b89469bb714f4261480987224c8a2c2c58507ea0f2c7a08ddb1e9e0ffc7638f3b1e8a20227a7cec71bb63d042c283f507963cec8eb8f458af615cc7a24ddb8b0a0fd4010801907f2102c7638ddb01113d1610786f30bed3d0676383cb0ac53cee1e58f3b23ee105c8fa4f3b880a0ffc8fe40e9847603a2765c46914693b1e07b85849d6b0e6c8a94e6581e2095a726c6eb0ee138c6203841d082647da6e4c5410a09298e1fc84051fe51f4634183cf298116163e884d50b0922a62a088a88fa30f2ca388a630fa20fe42038dc91c6137362088ffe8fa3298c1e594710fa2373471847d194c60f2ca3887d11c630f341e78e4c8f4314bc1c287a094331c5c50c8e3107963ad473282970aae0fe47a74eb59c620f2c06a855707f23d42732c3cb079a0f3c76385631c9b154c2a785049c630f2c1e683cf1c9a11cc2b185550aa2035414b85049bb7298c1e591f50822485410791de94c7298c1e58da51fde0ffc7f84da588160fe47fe4a63882638c251fceb51e8d286650c8584945754bc43244db879a136a50cc4d50e2d087e10f8dda8e2f399438b4a078a36121c22849e78cca396a38bc7170b0922a61e583cf11511c5e38b8513143228ac50389e7107a1e5c44385e11742025c3068a37890e114a515ca3f145620f43cb88870bc2111c5d04a2b8e2e144c50cc54b0a5628dc2938a2a940f1c5c2898ecb1432152c29383cb079e152c294852d140e22a45124a3f94c61c5c7268513147e369441e85851456152a51fc5270e2e144c79d87171c9a1612515c3cb079e14a4295852d145622a451f4f3b9d96152a531ca630e2e393426b85849e47152c2958a3789ae28da50cc4d71431393679185570aa63932791d2071e4a3c8c7634f398216) (q (ReplayFast.packedGroup 6 0x39f42c98ea903ee16dc3838bb51a9a177410a884f0ca24c5423e93731db911f6384806707c640a425586a307e63bd20eccee5000239f42c98ea903ee16dc31b86d70dde1ba42ee8ef11dea214442792c30ca207649b28e431cba040423e80470dc601ac189830d27b6051223ec85526da213c328885125863b940008e7d0b263aa40fb8da30dfe1c146e18215006a11645db8055106e070c10d835f0f91113e2899532839b4abc182863082db235446d828311ad01be000806f10223a52037c23b0472382a019c457000200cc7488f551e5201bc117816d1bae103c0ff84bf00b23af20b6c347066a0004078825280df115c0198f291eaa102c22b803300de0004072ce9103e63af2037c45700663ca40008e910b3e010c037805b0e161c24277870509fa0394319843f12c220343ba81c3054e127c377869481cb13bc27e94be806701bc000803300063c942cf820101ca3d74ab3847c81cb3c9400080030e0a1c1c0728dd3082a0734117856f288610fc12f8961100619440b641cd882a000400180430e0a1c1c0e68837087e1eb46e7865104be05b622c8eb881cb039400083470a020cd427787050b2d00ce037805b00020d1c280833509de1c14019844f097a165c072c0e502d912f620680010bb63a6410080f10979176e00085db0bfa1df60fd8e788bfb16c420684ef09fa127c00087090e0a1bbc2d38695058e4ba471d45db8b621034100880e8b2f11442fe44bd80023a646f18e0e889f115c2278032891f067c572447d90324f92227c40d000208542278e7904022eca227c40d03f62eca019c0011d0a164c01982391bfe3ac42278dcb083600d425e444f9d62000474285932ace46240728e268067000474285930066372c20d8035097a3ac2019c347066a0004227825308fa3cc475880e50066389a23ec77d1d6200047428593068e0cf412f827727ea3c84aad91f2889f559c5fc406f88ae01bc794956700023a14796823b068e0cd412a8bf880df115c41184ef0a02113c0008347066a095423e806f0b6e559c75c844117ea08ec73c447d80020d1c19a825508ae3a447aa823b0882102c5fa406f8b2e13bc280844f00020d1c19a825508fa0fec2068415000654c46e98043040220dc3d687b10ca2216403784471c0a03942478e2c80df54c49dc806f091f123c75c447d8b2e0004431800308822fd411f8df308fa08140788dba88fb11f42ed48638b2e010c11d906a904700047ac8e951ec608042068f63104616dc760482380023a54407c59f101e206647e8850902308fc6f947858086278a2dac1f303fe36fa2d9c0011d5239f40fa8dc288af115c02d445d9ae231ac31f8d88829f053c62844578e0a1c1c37983bf0eb5016e479805a83533a944768efa81e7083c2fc405b88ba3d4402d83f91e7903a638487070b8e1b2a02dced100323c7422e8f5100b63dc407985b30e161c2438381a91f02171477d80e90b12115c4fc45b38dd612b47c2445789561c2438386cb1e1e27c2074c5c500023a9438585a11e7a03a47bc41a98c6e0d1c19e8efb04f25362079c45d1ea203cc7c081a910324ff4768806726723bea079c01900b63dc422e8f511e3a0004752870b0e12171407989150b12162c79e88fd102206a67b08ed081e70004752820f1da237a477d8f61006a1e1202dc0f31bd2261422e8f51081216d40008ea5280210240008ea500b600d49a740f388ba3d447688067130a000475285930e160d1c19a8efb1316218c7c08f3d0b663d7c0798e1504a6115c4119415087e1eb403d81a8931711747a883fb1e7926160008ea503ee3b4222ec8f308b923f694b902a8b6700047528de311f911764c28f8509ee0cf41a184fd1e7a117473a84c509623b4418082e519aa10442098f711d0e37a222ec9851f0a11748b98f7088bb00047528f3d0b661b74208930308ba21424c2c5cf130a4f146f449858c82055473a49098e121c1c78248fd81e23852479cefb00023a94476c1f31da1115e79e8f7900023a941a38501066a13bc70a825b08ae0904a7948eb872a44c2472c33f06620b3a059c5f90b8e04cc2fa40af803202a405940a5803202bc05243d780320f5c02048cd802a4d62463cde11a5d208600c94f51b8111ee23d84771a651d9e08592388e2f3a5c92188048b0b1dec1e7c3531d850f2e3fa893c80571d844194021a5de22a200cc3cb004200640ca83cf005612821e5c0210032066c52b816307961c1492c854314910f2e00c819b14ae065426b88cc804300640ca851d14d100661e5802100321c5c0d243cb8032161438b8a57034a468c9e6811d0ece0f2c4ea899f13fa0d3c4638a250a1224f497788fc87971d9c00c8717034a295c8d18a3510420e349e6811d0e2e295c2c283cb11be1fd441d88e52a822612472c8c711fa1424a02898a91bf491444892371eda51aa3b3c0190e2e06949e6811d14ae468c2c288e5121223ac46f8381118e0d3c47988ed075614243b34a358e2e291452b4a1f8702393a4f4c39d284d271e35d952e92eb14fc39d48fd93d2152a463c48728e122a61a993e89043271c00cc8c70346295c410801914de22a40ce8a6909b6150452448c78346295c28688c68033066447e838d0346295c2978a35003220842a5883b248a22440c280c5269a287c4ba4a358032068c52b89e9033a49ec5344a1f9d2e) (ReplayFast.packedGroup 6 0x67c67680ab06ea33d4285819d199e218c6e28c87069e147c0ca817916a6394449e8ce90fee221c9d48eb68157067466788631b8a321c1a7851f033e33b4671852b135205ec0ca8b5306fe394449e8ce90fea1ff492287f3100a060c0c28877186e048c062847308ee11e466d8cd701564bf423e84f51e5d218e431819f19da142405b8cda90c7067c676819516a614bc05a8be7016e336c431854b08ee338a431c19d199e0d444314915a7d222043fa4909a48e201247ec285263523ce005873e90ef21dc2a548ed893204e426248e78d861af419e4059833633b40cc84cd19d2016426b8cf280b333b402c839f09ae1334679949319d11de61c094530ef222a2441c35528bd02f61ba8525023602f243bc50d159a142c67a837509ae13346798ce928f205ac02cc059199d218e422877b032a24f45a940598922016467a88498a3a1bee341849e832f0d4c92588a880b3065c566884906aa1c3424885130df621543fb88a919ee0164377849e90ab1e5c443925090931c341d286e10d6633dc3af88a92aa21fdc272c10b09c9016638685130df612443a58ced153e016237dc3a5092213a428d8515098a130466d8ced0ebe048c1ed8ce30a5611dc21a854b1076491440e923708d637545a940598a161bec9698665190e016475b41978a3e3ef464384911352065c67b85410e961acc4248ced098a22144478123248a1dec91b954116a60df46e88c370c66127a424c4910e9633b42858eb70cca127a0cbc49106aa1c341d2872b07021d7c1d5853d0fea22040cb8b528e77150439d4837870220be1a788238a26500a40cc519102f1a0ca1a48118f2e221c7a392570e25203e3a3836f0e49203629f85190e7e002c3a0424fa56a2012125c24b049e0d2a3f2c91d127e06e44c647c9807a42a23d8c691249116262bb8307053615b42c4477da9fe114a3bac373287e1a0494c861f0679002e2e592990c06002a393c6b5102d1c2e30185cd06791b4629e825c8d971b449af86ca803300649ef46e380323fa2369c0191cf51b3e00c8e208d730064a7241138032044a351c01925c91a6600c907e8143006405046618032448a321c0191b8118ce00c93488bfb00644174131803204c22eec0191c71176e00c8eae8ba700646dc45978032384a2aec0190ab9162600c8b9c89df006435c44bf803252aa25ec019294511f600c92aa88b30064a3444578032515a212c0192679106e00c92f487e70064393400b8032002a19ec0190b1100b600c802c80b70c1c9674055aab23ab2019c33d00b600cc02a83f301d6371c20d8f0687e703bc19ec03300aa0d1c19e82770002174c10986611d5a388c76a82651749016e02a85d300660004109803300b60152171d2c31ce50a3e08093ec851b0d546d98eb680b719845d94059911a0ebc24d405580aa016402d41c39b8e00040ff8e8080b7016c01981c2838b068c3ac41c38e0a1c240e180e91105070e000833506860b4437682110bf103a6376930e81ab00047408f1305563922037c00100de39f46fc82411dd1016602a805b0066070c19a870b0e120cf42778705068613f402c82f90dce035498585f90aea542c0e240d580b60a3c2ab81c3006601641a1833d05f21b9c07481410c82171c1a3870704f20a3406a88e713f2257438b89dc851b00643858709051a1622147c05b038600cc02c8343067a0be43738348851b168c441405989ee13f402c828d051e1b4c8b984c103320522147c28d0e0a1c1c0d1875a851b0064035870b0e120a3414780890bca17ac0cd81ed0b110a3e0cd935a851b1c2c38487050e0e0a349ad81990ebd0a3600c806b011217942f5875f0b1206640f6c0290289070e019805b067a0d0c0e182f700b1070e07581c283b307cc75641c389ee13f426280330385071600c81c50bca4e420e2d30f093d070e19e834305ee39841a3833d04ee3c647118ed51d5a12c4132828e80b31b9c484405580663c2201ac00104021df2019c033051a016a019c001006611f401a85931cf900d625f805b00660fcc23e842500b23aa416d80010dfe01543218851109e4b0c328931508b20e0c1df81c51d3e36b401a81c3106e0a4ca2c87e502aa0baa0e2c0010e0e1ba425e86cf09563d8474680352581015623e803308ae0fcc25f842500b23aa40e280010e0e015442891210d3a07b202ac2e303b211f40198ea90b6e06ac961805510910b8e22b83f308fa12fc21281c50002085448b41d980b600cc22b81d907e611f425f842500b23aa416f82e30b6e1bfc38287070cae1a6435085dd1a9a353c5dc884f0dde0c543288dab1efa341422c826d06aa087698e83a880ab016c019845703b20fcc23e84bf084a016475481c500021c1c02a81ed842a2ee202ac5b700021bfc34e85dd109e2154328936d08b218ec10e8f5d1d32369c01a81c3106e01541ab87c880b3016c22b803303b23bb425f847d07e600cc000805900663aa202cc0591cfa16c40f68651109e500225fc1c50066370a25ec6e910ed071623e83f300b6115c01981d901d600047548e7d1dda387c2c981f704e6017c0e2447d8066115c77243f388ae00cc77280331dc2103476c41d99dca3b8420b8ee5000239f475481f71dc21c240ec937d1dba11f477f84ab07e6246223ecee51dc2076423e87090e0e0b6c93b86dd1de911f60ec8ee50002))) (q (ReplayFast.packedGroup 6 0x140c0229502810b06c48ba4031928a00c417b808486cf299430b8a0e810b06cc00f81b5010a0d2a17bc3bd00620d9c07881b105ee40bc81e82f78362090411f913a82b7056c120823f226d056e816823b207500c61b382f700620ee4a808bb906c60ee4a80898b13c606cc3ce815b01ce27d413b8955050646ca4f1c5750b0e1a540d8890b13c629a24c5c3b92a020d8c4c5890b13ea24ba4c5c3632a0206cc00f802917721e740ad80e7033227d413b898b12fe23744aa814502520784871479d83620904abe415b8362056c11d957c82b706c48188f8903ea4082018c2f706ce15d400b81b3003e161c0da81b106960f040208c010f5e068c04b80311a9e0854187887903623be47518f830476278a018c15b02c2058c00b801f062a0c2c18888d5114624944858031122624441ae87010bc2086c1c4879c85ef06cc0da83bd06960efc0d88c012a02068c17b8d4f923e135c4914367800e0d9c9374a69a51629a48be81f51fbd277606f8276930706c4abc47ffa28a46ac11c903e86cf0d9c1b18017003e06c44c181f107720f344c98d4f01ee03ac078808907ea108c01480170242368c0dc89dd216e415485790ad0ffe42e26d1c1b100064184895913f2236408c812913c9a9f0d8c4c1899313eb0ee41b38363036227d46a6d57d176b3f540fa917693eb06c4abe8029002e04840dc81f303fe27747cd4983976a2ee41b383631186068c4c18a5b010e13544fa4983930633562898bd7a5ce2e824c1c0870346260c26a8990976b06c45da8bb9924a0d9c451851306c624441dc81990346235448f89db0a5e1e543cf9245111e4be493389131316248a5dac3b904212e760d981b506ca5444a86834a953f264c52f866714c929fe52c89910cce296a537c62906e65442534c1ff03e63f4252bc01f005206d40a38fc9029528d631595109317007c01481b5071e262c51a4a4592c64cc251ac1b51ffd279e3a594ca91570e1ca308ec882ef4a9c0bb92fc8f970dfc1c089048edb396c4574261836a0e640a086bb0601096e12d819f0336068c1308029002e04843e581111302237450a8353131a54b492287f50eda26043938ec312fd098612d819b0346067c4f388ab1166098445049e78222264a12dc19f0346066c01480170242096c3e5c8ab116622841a78a151ca222f2130c34f0e96154449e8e5111a21fd4a6988bc84b7067c0d1819b0052005c090825b0f96279c4e688e30a263d1c28a8795248a09843a58e5b13a219941c692492a9e26f2130ca1504c226f4393878f071a27424f3c3590336279c48188371e8e24143cb874b0e4e1fdc76188e093cf0dfc1ac89e7142a292ca96954f0f4614443cb84d1143605bc4fa809710ed285628a94a693cf0dfc41747cb84b6260446e89990a2a3d1c3ca92452a5a26344f392488edb22a44cd46018c021db4863840f217d1db61fe8403218118067d18fa107ee3e92136c4850ab109ae065908284c32f5c4d0425b8ea2146400b802904b61564279868329364d0212dc6830ea214642c185750e42516c244862e843b1a0c924408f85ee06cc0d889fd011e22ac130898106f6087493787051d022664289895b2a66183404b824104b624ba10ec26d011e27f41308981115600a400b81210742266c1ce895506a605740c5818f0e060dec1358153215a415416e821c84d71c0c1bd90e320b209941358273074e1f2c3fa426d93fa023c0148017024206cc00f81b1028a2374094909b21aa055c7d680f121d6094c80c823913b909864fe808f00520bdc0d9801f036a09841a58393028a237409483b721fd09860cc801f0052051446e81291cc1023e04788c2843b09ac132821c811f0444014801713fa048485e82930052005c4fe812105ee1b5c0d981b503623dbc1a58379142a28d40ae811106b2391c85290ad148a09845248837115213743fa87f711221fa43cb87df0e621ccc0b794730d4209b43008235011e1674335886f0ed909865229347022242b4723835902ba0a4c1db89bd04c21e543ee89db0562141c9d44261876e0de492287e91d92238c1ce818f04c22562522c379148a29241db89d094930d64a014a458a1a144c52e875114f528d650a8a3511a128561ca8a14946b4d1c45e84a509220de400f80290cca1a0c37088cf094213a451a84c511660e4c0a24a3586b6141c3898a25911e1decaa0426184d6098483c4a158742280e3a581a493ff1504a1b42f7802e007c014816302c227f409082f7028a27fc50188dd0252397a501c029003e058c17b814503623aac73f8e5f1c8a0b941558f171e221b8478d49ff80520bdc00b816113fa0484457905712fd0bde19d8163003e00a40da82f693fb06d40d8868b05a127c60b0870506ea49ba4f1c949125e199c4a549dd925e044445249d58dce17ca4dbca03142a26dc41c8a20933f37b419042f785ee262ea4482f892bb1b0c39d49198b924f9a3d7c16502ce00b41f094b28da70e4411086d30f5e54f2369c95d12320e44929822106c6094c0e8898b0da6036413b498b8722037499149859c6236944b0ca631fdd15ee4b0857b225a44aa4b0cf93228608147dc495d81ce202248cc36306860004168839107821c1438381a30d161d6248bc9ff030521de28a92a109f61282431c37d0c170a14a3e41798452182a02cc38106fa33dc02c8c368157) (q (ReplayFast.packedGroup 6 0x1c5c4dd406f80de0156a8093f70afa15d402a40d58fea419a061c525275501bea808031036601bc02280eb04ee09ec1cf940e80df4fdc2f7806f0dce007c01480c301aa05140cd89eb09aa294a06ad3f700de1b9ca8080eb0186295c0d981b50f020be4130839b14d625c447c87171461030e17e81c3135101bea8081f10062160c2ba81b3036203c407b80eb00de46cc0228277073a547c12d81a5123618b48f491ed229242140e0904080df03dc0788683128a160c2ba81b10c5a114c1b387fe808b25c44a28285138500c6018838f008a030c196831100de067404740c380de01140188391071e0e541c9857d003e00a42c386cd0186253c482897b14ee03540a281c3061e07b449340d58506249c1879501010e13644fc40c38b0e00c41ca838f0afa1b34037804507220e4c1bc801f0052030c187814501aa05b429d81d9121a248c34e812921ce0994133818683b306c40ec869d025243740f990e683b32524141897681ab03540ec869d11fe25dc0f6c1e1025243820ecd17f21e2078409488da81ab2354491869d025243c2061c58700620e541c7857d0d9a01bc1c980c301aa070e8d890eb05ca45da06ac01f03d9030e0d88031065a01140da82cf05a2161c1ca838f0afa1b3403783910186039406a89492576242a072c1b112ee243434e918703e6451a06ac2830d22042c33280e51249030e02285752a02030c2be805480df0114018838f065a06d40d8893100de244c18782d1059e1a440858665135e04743b6406f871e0e444ab832d036a06c4141806f06220b441e686ed236501be1c7839112ae0a0c19681b50362035403783b305a103560d8913b076a44aa037c38f135a161c1ca857d0d9a0e444ab828303e226c41c9801f005206c403781f7076e3d6c8d991d5239a1a6c9b481451346108c263406fa3020ed48bb404580620e3c02289a880ab021c2f8404580aa1c34022803107220e3c1ca85830afa15d42c3864b00de1b3434a8a6b12e2253434e8a5e80df01bc0af8055008a00c41bc825b01aa00c41c8897081ab25144c9829306b61c042c1857d0aea161c10d87f1111e177c715406f80aa01140188391071e0e4c1bc88d711ba238446d829304360d7c38080d50fd2057403740d586be1f74158811100df0674450405580620e4c47c805500620e545354055808a00c41c8805512560e3c1c8895712aa1c0c0af8393003e00a40a2812900de1e8c95f406f871e0e444ab829306ae0de43ef87c716360ecc875405580620e3c02a806f01aa26b40d181a989ae269a06ac029071e007c1c981450b0e0e542be86cd06f203544cb869d02520ecc87e40d58e06057c149945928c62522037c0550e06057c018838f06f201bca3c894b29a22662037d479135d0156018853b112a0de43d18185018a0de439983b7046101160188391071e0e541c9837900de01144a58a7b1332240c4d7805512f1011606a803107220e3c1ca83790e02070c0af852f008a266c4a789b112f60d6c10d82930f8e1e8c97c4045838606a40188045071e0e444ab8393003e00a40a28129076643fa022c0d5038614bc0d480450dae00c41c7839306f2069c00f802903b21cc4a4086570b7218ec4c98669028a0b1444e882b099a543a162c2c523020b9487942c584ce04a487442318c6e2804134826720ed07660e180d500620e3c44c87a903b23b244bf41d9912a1e5c018838f2592067424d88ae838706a406a850b0e0200c41c8838f072a0e4c1bc81b111ae237448288e111b60d7c29682930436070c442871503b21ccc44a94591d4208ec77b41d98c7e23ba0e1c8910fd21ccc77b82671d9906a61db803081ab011412d803107220e3c1ca839306f2250c52e88f7134e25bc02a899080df51e402240558526057c38194590f463b22022c66500620e3c1ca839306f22a7c4af8045129e24bc4a488d71262250c34e942928ba225a022ca9f0b0e00c41ca838f0afa1b3452f8665065a4f5c1c98395071e0e44332895f008a0ed453589a90a5a06c434e89931e2a1a741ab8735236208c48a3404594ba23dc4d3896f13220d5c0af853b04361cd2018c031008a01540ce8029002e04842ba85870e0a1a5416240558062015418a806f01aa06a448540d5806201bc022825b00aa0c5418580d5035306c40d440d58dfe1c1438381b112222494493891f12260d6c2858293070e36bc7528efb046208ec3f4905e80df0efc02ac04500620cd41e08055006a4fdc49040558b0615d4382862d0066005c2c381b501d21b9c2f782f903b201bc76a81c31222244c06a8f19051e01520e1c0f1038507660d8890b1daa0764740404580620cd40da81b1008a0bdc18883c10dda0b4217bc031066a1c142c18575036a06c417b830f2a020b44167862d0cca042c08e80f100de252c72d88a485ef01140e2c57d0aea17ca072c11d1cb6228a061c30f27ed00d60d880351dca39f40fb8ea8806b06c401a80e4808b00c419a87050b0615d40da81b10c5a0114168830f0622068c061806f1286135c4a440c38362068c0788d4f0b6600d42da8e90808b00c419a868b008a0f04409819d058e068c0cc857d0e0e4f64014801f028a160c2ba87050c5a13dc27e8017004a4a9c26280c300de54e44a140458e0a1c1c0e24031836606d401883690696001c30689f1002e009400f80410186) (ReplayFast.packedGroup 6 0x230c0cd85de8cb70d4c3bd879f127a3d1c08888dc8c230dfc47c45df86a6290472888f88bab1d2c3e845b3812e094a281c305259d13960cd8902808b06cc022940f04f10796289950503ca0e4e33287f709ca05321c3c1b503620d9e1688e6b059d0b7e1c083530a260b7a195c38106a606d40d8851303c6385c0cb42df83c645ec0cb420786a6081c3fb893d05bd081e28981b10f2e221c7a385e110ca2e843dc88010216025c11f8241144219944cd814d064221dc18287fb13f2249c3e185d500f2081a16fc19b12090b2e00b8029254e13b41658120837b0e9480941a78fea05b692288910589056e1aa893c821f0d549278800818f1bb437793f681331e5c24d406f836a0e6ca1c4033836201bc04c8665006606540cf80c706260c343788215010e1a0c087815b112e140c1d587f7110e07b42d989ae82b700c426a89b4821f00c41c989c0818f00cc0cf8195013201bc01885750b0e043c34a831913e20e6c1cb816d018e23dc52e815b1bba4e12063c033032a031c26b88fe818f00c40198195021e02642ba85870d2a01bc18c89f106f20e6c1cb816d0a060eac3fa8891248a1fdc16d81a70362057c2979237030a017426b8949113e265c53b89771ca20494381946b0e660a14a2c80c70b7209cc14a86a9223221d40de876a821f00cc0cf8031021e0cac4e4410f80de02641608033058e4fbc182819f032a199400b801f0052009408794eb05be23dc4a18a5b126e282a16fc89707561fd43fb9245110e07b448189af055314bc97c41ed8a163ada087c691013100ce087803314bd06a6a6987f4806700cc34180988067026403780330aea161c182830d0d2900ce018806f0132199408781a9155200cc18988c914e20aa44d641e39ef60eaa019c03100de0264332810f035215d42c381b10d2a21e41bb86e504b608540d2808702c619a40c381ed006649bc0c594b903c60d9c45241e38a1a13340f141a9939224cc45989cd06260c341ae8513130226844ed811105264bda087c0990cca01bc01885750b0e1b5c0878695060a06a416f88b3139a1ee44d08885248a4be429c89ba85bf1994554837f07561fd43fb9245110e0b7c45288af119e4be426e953685bf19943dc89af25f214e451c42a99ef63b0a0d4c1a9070e238a0d4caa90552066c0d484d712850aa648188a111c23dec85341a983523b0c3fb88870552233c2ef88c085531ee426b8a5a830f058c0c3410f821e134c520410f821e026401881a50d220aa2162cdb122d25202154c0170052048450a410f8062066c087832a82b7250c142896e821f00c403780990336043c33481630e0a005c0d98029036a06a4182839902420d2c38d84d7128623044b78991050a044485a410f8dae0b6c348831881331a6c0ad8099032a043c2818017005206c40cd866912862644460812112de04440ae837d050a086c8518e4121660e9c154931c821f056c04c81950d360b1403781b1060a066c3348943134e23044b78e0306a20574142821b06421fd43fb879705be296c380895b0bc21fa43068241021e44ea16fc1630e0a0dbc419949d24dd0b761cc81b502822f6a0f1c8bd131a24fc4b582851c11026626b8098821f06c488c858705ba0b7c869913903124d147d38273226902660ad869b058a01bc0d381b50362252444f8351033606543348a59119225dc286815d050a086c1be83a70fea1fdc3cb8887247205cc24d810b021e043404c8997060a0b5c4d6836f14e21c045918eb70fd2185430882410cb6078a44bc37f06f623823ffd0b523a60aac89d415b82b623e23b6c53d0ab1056e1628a5f058a01bc018876d0ffe0c640cf88970d36140c1bf82c5036624f43fa87f7248a221c0ad8a5b0a5e0614062878112f2201451c415b8362135c4c8894314fe4c3441a815b016e282244bc91b13e20e6c3b047ff8eda18ee1b6863a8edb01bc01885830aea069439a83050a2a1db4a9188330e8e18bc2698f49134620a4527476d8d362aa4728893d0fea1fdc92287970ae61db445789a30fe33d1c3cec10b2aa11db697c85392aae289a2b9c9af119e292c97c955109ba15ca39ac029002e1cc609084a48d370b14018869b1382272428a94350dff134c4de469b89ae272231dc1b50362047416b438783360cae26b89c083c7078c88c42c580de00c4189830d04b60b144998981134227041ab82930c76238c0ca88b302ba126c1d7866912b2086c1c1832b0e061c044e88387139919a60d9839d13b918ee4e0817d034a147ca1a84cd13790b1603783130a060c3412d82c5006206942d988e11ca2268c2dac51f286916ce03783130a060c3412d83931d861fd492287d511f1140e1a78351125d0e4e4c889a71c1a23dc1a78129122e14e451642c580de0c4c12d830d032a0b14498892f114a250c1bd850d14910b16162806f070e0654189825b061a0e4a27ec891077314b4399439386a20d9c8a589911182269c52e93e312de55040ae82930e06086c98e4387803e00a40d887451dae1dc426586eb01d608521b3c351229630f41d587f70f2e264c24d88c285ef126c45342c5805201bc00b8313032a04840b1825b006206c41bb81870ebe452c02291d3216a44ec133c2ab132507b64c888c114b620dc52e41d99172126c4c341c389da4bf20e0c50b0f89061e38383a124dd05b647189d112b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dca121c357048522763828e9a8cc30e5c330489786fa259243cc34f266521de1c2946290eb000478f45db860e176a15ec001057920e61c28ece90470dcc7b245dd86164e921a3c3470bb920362a092dd02f2239a405c54111ce1cfa404c5410ff70da41ca84da8cc70a8c33144db8e9223cc26d47f18e8a05aa3e5d3770fe91d361ca874d29251f0e4ff87918ec612a239ac50b17a508c624a84a083cb1d1c406408f86e618a4a20406f928a160c2be81b3036a06c40f2806f06ca5444129860d000e1c6c17b834d0c960ecc1c783b7011e039c072c231212e09948cf408f86ca544430680070e3606cc0d882530afa161c4bd89570f3a03c404795010d9a039238dc1b3036a1c1c1ca834a85ef0d940f4406f83ca25140d981b105ee544412b923d06e60dc403781b104ae025ca88837111660dcc4e685e10f3e223c0d9923d0f72199439a406f83b2025c461804500de0df405c87ca80df011446181b112f225bc3e185130bc2255c3cf806f111e20044bb42f783ca25140d981b10c1a270c3c8832d06f2094c04b82f714de1e7438d47918c1a001c0d981b505ee0d36382943a85ef06c40d9879d03d2230c1a6836b03b20bdc1be882314c90bde0d881b30f3a0114461897912de2e8444683af05ed07960f28945036606c44e183650fe220220f2c945036606c43ce88c3036206cc3ce83530ff60dfc3c8893d0fea1fdc922879712c6202c0f2923702a648e2405c1b3036a06c4382837314de5444129860d012e001c34d834b073e28823fdc66911f11fe61cf834a8fe3039c12947cb802e007c01480252a661a6c2868a0a8f870d4c52247af8702256a3cec371128d1e460d3893c8e6736c4134948083d3160c2ba81b30362094c0f49510814700ec05193108e37230c507869b8a2254ca32dc23112e118464c185df230207dc8e645df83e608048ce45b38afa15d4618457383621396abe81f303fe3f121c9cb9d00610e1e149947283770d4c0dd4377a30243cc8ea8a0105ca255a195c1b101e23d6a16fc53f0e810b7697e8017005221dc090869109d90b2e45988c911a220e445e42c18f7a096a130c50b1105081e1a9851102e107960228a5a83b307644c0406f80de0114a8b406f83b2230c130806f106e1334527406f84c20e640ec88c3074a06d435a818700de0c041bb812303ca02643fb41e58a1a0d4c0d883ab06420c8c4b1879102221334993815903fe24720ecc04511860e940d889911332079416081d9107620f442292450f2e221c3bd923903da042c33282cb131a54b446e88a91336061c4b1837683b30b0416e81d90cca081c0f642dd802e00a409041d9858214341a981d905ba05ca0ecc2c103b20b763ca9245059613344c642cb84c2124492486bb11ba13a440584c483b30b041a9820703b22e82103c88f099a2634130865a83b31434266898d24a2098428d88dd040e0762160c97f06f614341a981e31d86256ca9986650fee183404b87972472042c16092a3130d0b061a981b1145629144974207888a537a0f2c0451322135c4cb40458bbe230c160804503ca0b2c16e81b503620b7c1c3832b065a0be43638a77040e253a195c1b113520d4c1bd8ec30726078a16ec04510e90b2e02285df0aea005c01485870f860794160869b1185079602282c10bbe230c0da81b105ba1fec0f282cf02160b2c1a981b303620eac3fb87970b6605ba165c2dd06a6160c2ba894b075621743fb8a1b0f2e05bc04b84890c5a114a0f2c5df008a1fec1b5894b066a0ccc2ef82dd0a7a230c42e8a1b0a2e12441658504808b299446185df0582096c4fe832d06d607941d2825b0e96011438d41e5874a096c29e81b129260cac02281e48657225c28b84890ab10b0619582c10d2e177c461873309c90cae2ef8575002e00a42c387c30656066c46185df05821a5c29e857d0aea007c0148491098a048c0a2830505de17cc30883050e0e0d4c0d981b107561fdc3fc87970f26285408582b71e8e05644b389248657066c46185df06a61f2c1d587f70f2e0cac53d81e30dca3d1a195c8c30bbe0d4c1d587f5033614f42488881113a240a160c32b0bbe230c2b982c10e67096c183825b0a2614f41a9801f0a2a1244345924910aa131408592af0fee065c4f38ec313610b062ef8575002e00a42c387c31186177c2b9873306fa0dfc1bc832b0a7a005c00f8491098a1e7438382c1030e49bc3d788da8f3b0dec1c087cb028226c2399c3530756078c3fb86650f2e1fc22b9c32b0bbe230c2b982dd86fe0e041bd890314f60b744d745738a7a0d4c1d587f70f2e124426281230ae60504481891709ba1ccc0b886e58cca1e722b9c53d0922131400f802903360512272c8c306a6096c18389af06f60eac12d85df0956230c1a987f50fee49143cb868b0ae61392195c5df118621e412d86b30dca0cac5324897944228ac4a7432b94d60cac15f955090f3177c4618353002e00a444f8a150216048415f88790d8e061c4d78897120604a41e789170fee1374994489f8bbe230c2ba80170052161c3e18353036a06c444f86c70582061c44b83ab03c61fdc33287971e720b5a44fca6b113b0cac160c2bf0582554243cca7b11521fd4448946b0a6e28e243ac5df0ff715d400b80290b0e1f0e34a81212aa11cce1a981e314c91c6e0d881e514d51a6e1b583868bbf) (ReplayFast.packedGroup 6 0x10407b8057004a061c01f81b30f3a065405187630ec20dd448640a38062061c01f85830aea1bbc051875f11ba070c31740a3807e00c437480250b0615f41cd94c50a8219343a14085836606c492e4057806606c40338f57004a06cc1cb8056804b007c01981f1002e06c401f8031030e0c7437980671eae0224374857d004a021407b819103164dd46fa4085807e00c401981f1030e0c743778317004a1bcc051808507461d2c31d81a4804b019c019803f006207c40c3831d0de600d418b80170366007c01286b903b207140da41d9806607c401f8031030e0c7437980a3006a1ba418b81631ba249bc1b7819b0ebd021613d8031030e00cc0d880eb138602147ab40a3922219a4051940e838b248c0d240a3807e00c401981f1030e0c7418b80a3140506d60188187134200fc01981f1063a1bcc00f802903620514471812921a643840fb90ee80cf00c40c381b4806300c403381b5810a270a018c03f038a00c43a982f680cf00cc0d883cd036a07c400b801f0ae644ac8bb91b10112108c1fa91a5234e4f4c03393872715071601981b1079a07c40e241b5806606c41e6803f03e215f42ba89d4830f00fc01981f10afa00c41b281872a22377c01a418f806606c489b917d03ee472a0c3c03f076a0e4a076c63f04e9031e0ff8fd2818307e47e0406f806606c485190ab03ee42c201fc03f006208bc495803300de0caa01fc9c3007e021604280328147005c0d9801f004a1c1c1cf86b8810b0a24037403f806607c42be8575036606c401f80852366028c18f831d057e3be477d86111eb60bb415b85f708460bbc26340a3a366021401f8033002e00a430880a30de216d40904085818e00fc01981f10afa15d40d9801f0052161c0d892a52366030418f831d028e0b1c15f82db1df244ec8c08611237e021487986cb0b8617dc8ea83f5237612d43c240c1a36615f400f92a50066184401f803303e215f42ba81b10de21bac2fa913b230203048df808523aa0fd42e182db095a1e148dd40c7a366058c01f803303e206cc0638efb2779031e01f80c7018200cc0da839906021bac30840c7807e00cc0f88017005206c4063830705de0bcc0a081211df644ec3088f5b23aa241474387e5095a46fa063c03f018300cc0f8831701470b1c15386d7006607c400f81b1227646043088f5b07a202142ce9395084647541fa85d9237d01560a981571f5500fe01981f1002e007c0d890b5227618448d98f5b007e015436b86f10dd602148ea82ab0b3a195c3378871258a02241fa871f2375015601981b11eb646cc3089181227607c42be8575003e00a42fb83f5084646ec8df93d300ce170c4019315203e0f8c9c590f309564f048ea403380aa248401981b3036a028c06083652a221834003871b018e0edc1a68758818f0304490892b126606c477d8393076603b2060c0a30182015449989210066160c2be81b30b0e06d40d281630cd2031c0ec8373069a061c1cc818b031e192c366837683b3031c06080a3126624840198017005207a41b58121216a06c489d85750b0e1a5418a81d8818f015406081a501461d8c0b18055124200cc0d981b5293a0d32051c933014646cc49081b300660b2c92f80c1002e00a409080c70949028e0d889210582030400b8029036600cc165925f0242094c1b981d90ca60854075825700aa069433485830afa15d4315843f01461ba4a16875e814724cc4908033045e06c48e6903d227642042c980a28ca724cc0d886f30de21ffa18ac2ab23a50b2e0608921002e00a40d880f10422085418986f10e610b0649081b112560c5407640c1924200cc0d981b10f3901560cf8921006603041b9951100aa1c64aab80c100aa1d1c0d88921036600cc1b9825314de0b040d181b52a221834003834d06f2025c49986ff05961a6c4db405581820b044908033036206cc1b9825301ce01540d181b52a221834003834d126620cc2c1857d063224341cb86530cb6473a060c9210066242c06089370346230a49bc92100660dac0f440c18b0615d41b880c11469242e4908033036606c4495925f04a60dc4461c0451216230a499c921006608bc03749318d66374237fc6ff1391242e4e6825b12162602497c4a9063924ae0d981b126ce00c2493c3512525249648492cc92470b04022491f8d063d2248ec36f063d244e19d84f90e81028e04680a29223160c2be864c921b1c1c1cd926e92174d744e4490582c20dc4937490386d64d7a16fc39f05bd15ce0d8957d0ae62ed247fc1cb172523de35188f691f3013c25248f78a3e11f492448f385425212388c3550e211eb634586f8825f04bc3d6472f89ea13cc97e872f254d23be287843509cd23b637c83d10df9238624894ba91bb0dd4a8c414b802a00440a548db82ca1164a9e48d78a5a456a46ac52b0a522f0a468c7f51151233e1cb9322919315043598745073e1cfa463c3530fea1fdc9228797246e054c0b848c1872e4f1a45ec0c11c3618a41f593ad04ad19861838660912f0a1444b424b8002092a3d8c51d0f6111ee23d88c69173101c53148b3882636922d8c337278d16362d8858c8edb14543b6421d8a3a0872457c54311d9229e1b292fe851f0e3c50c404b80960a3a452c3071efd228e2909542868f0ce41a348a181562b32393c74b0e4d0cd619a8f52913f18846da43578842)) (q (ReplayFast.packedGroup 6 0x14f4248855d1102149c4fb455d910e1e5c7a386e50f71149e7b389fa8a0f13641e544ef8a7a4dd21e5c3cb14c111c634883ea879706841e584710a2a12f45118489033e0f2c0cd817713f6241c2688a510eda1d4453e84ef0ab90f2e0cd851511f6067c28383cb1189141e23885070a7a15643a88a668a0f05dc28389ec879714ec28983ca8a0f134452144718342122450841a1833e0684462835308e21d1c533819b11f60dfc72881e3148624f433287f72aa21e5c267c10b040d11c628a88c50a2205740d0853f078a0f1c2ac8473033628cc47d837f0a7211c44b9948b0c6e11ac40f87970836276c38089951066299a0d0ca6d034205dc0cd89ed11f6141c3a88a61099e290c24885272572265429e834f1229149e38c95568a0f068441989950a0e067c4624507870213de2888a4887970d541e383c90e06057c1e544f3a77619ba0d0c19b14da23ec533870309e614ec0d044f382be0f241e3850f0b25136e528898f10b6291a238c0cb08e112fe1cf81c482ef05dc0cd88fa896b04b443c44b185363b4a1dac3b50cca2e9c276860d1ca64bf21aec6650e2a18345d341a18a6e23c20bbc35d034205dc2458f6709b50d760bb835d09163d9a238c3c5078e14e4236818486bb068451e837f091606840bb85190a72067c469835306ba06140c1880525f21e3c062812312fa26cc528853d0ab20eac3fb879726ea1b24467895110ca288c7a48719246a00ca1aec1a1033e234c1a99552834305dc0d08755138a05dc0d0875114c215440cf88c509a622a40d48a428343122c0bb85190ab214f41c681a10f2a49143c78a428343067c0d08a11118a05dc28c8559034616ec397835306ba24d20d0c17708e2122c28c85590a7a068c0cf81a11e6a12c445f88b527d622b2258c53b071a1c0c0af83c9078e14443f785750f2a04ac4ed898e88e305dc3aa819f118a14ec381815f07920f1c28887ef0fea22a44e241a1834214ec381815f07920f1c4df819f117e22a4288948e834314ec1c6870309a604ac2ba819f0a22232a0bbc48b14ce12fc0bb85150ab213cc27a853f0342144c28784b4834316240bb84bf14ce14542ac853f14a204ac29387010aea0dfc26d41778b1205dc094812b134a14ec25f8a6702be14542ac8a2908e225b425884f909ee1c041e483c70a260d843f7879513b61cbc4c78a0524aa21944a041778a760e3453387010aea144c462853b097e4afc2c48a670e020e342ba85130a1e141c2ac84f309ea16d43d4889928a606840bb85b3137116d645f8177140916ce9f58a17173e26222c4c4bf0ed915d60af83c9078e139c3d58182897f12fc5334573835222a225fc4bf09de068c25f85730aea067c2c488d28b271fbc2c1458986aa154472888bf0922161e44085838fea056a2bec087281115d62b9819f116915ce380815f07920f1c28983610fde1fac3ca87f5110a1e8c7a389db0e264be408586650ae615d4095893d2aa226fa2bad2bf03060dfc4e945738216054c95f899d22a626ca25fc70102be0f241e384bf0a260d842b983cb06fe14d41b081e3075619943fb87971e8e042caa88a428ae71d3c4e244bf897e14e40cf88ba897f1cac2b9819f097d15ce29f819f06fe0d547288917117e048c09493750d8e22c22aec8d30a261572136c51704d915761aa870102be0f241e383cb8fde0f2a277c5390a7628f226dc1a313a512fe45a874f11a512f629f874b0ab112c60cf88be88e3122c1e3815f096214e41e487010fd6143c289850701960f142ac84f309ea14fc40287a70eee11c431f84b5944605dc46944b18f462012124c249057912b695c86911c31105620a920f07fa487220ac415081247ea23ed24511221cca22cc29b260d115e4ed8eef2499106e1e383c90fd50fce1a7811107c73dac0b743b786c2379a1dac51b1cb61ee4085888d1dd645921d9c61d00590e8e28e826687270e5c184949086ef18fc59a42ab872a0da429082aa867b052c9b5432b896212b487b4315844e025217bc04f272d0bb606f827a85bb1d2c4ba42cb83362d9a160d0f7095a43f215fc5c70dce17c200bc01711ed0ade00b88da8557005c26d4275802e1fea133c0171011096e00b880a842b005c40641e9802e1c2a0f2c01711cd002e00b800a83b3005c3ba41c5802e07920e1c0170b11029600b80a4815f005c05741b5802e208200cc017003106ce00b86e28227005c08941b1802e1a8a0c8c0170d31028600b80a0831f005c330418b802e190a0c3c0170c65034600b85da8147005c2e94085802e2272037c0170ab9019e00b84ee80c7005c25f4057802e12f2022c01708f900fe00b8458806b005c22b4033802e106a018c01707e500b600b833c8053005c01640258496076a00fc0632741005e018803f006607c42d98029033e00cc01881f1030e00a401a831f004a06cc0228067003e005c0d88f570112122c01f80f100824d7c3ad92b90062061c01f8035006607c418f81b3004a007c020935f0eb602142c1857505ba18ba022c031006607c40c38035063e0db41b78045138500d60128031060e096a014c01f006607c400b81b100ce3d5c01a80250062061c01f802901d603dc078804100ae06941cc8f7724de0014068818f01460c1c090826700dd028e0188187007e00cc0f8891d0ec5015e00f80330362019c7ab803101e2) (q (ReplayFast.packedGroup 6 0x166621a80cb0b310b3617082cd254d245626b8d2a8bfb150430f86250bfa079496e40ad828604ec056491389221d8c34894c092231a4c170490d89221304039937492170e041bd8b56920f22a462e490587020df463341b38a4206ca480c18b042923ee7a48e6b22c121262488848913b52e435b889c91ef16942f848f58e8a532a43cd2450b05178e1b985e30dda1e1c39440ad90f202b401448f1844a09623fcc70704421fe239cc7070e7239bc98246078bfa09e2048c607012123a66ec874091cf050c09d802891c703fc12c48db884a0962469c287064120b629286b7105a0762258c3070961232e1c0852d06aa245a462c30522c5230e19f8b948c4f0a6c18046218c4e1884016487990f200a245fc68507d51a8e0008ef288770254a4f843b0d4522ee6498d2b290e34b245bc5e30bd200b2416c6ad0dc220b245ad0ff02aa3fb2458c497098922b686d849e882b1054ab9489d892206c41704189827e06240318879884a2b7a439d3f5250120b63c388dc8933008c24c941c905755046574821aa823312406c2a10699202e3b0891a90130d54a8e480187ce10a2063c0c722511ffe24d8cb48ff72394a25814c8fdb071c92f82570e3238da0a8c15121791f9e24284288fcb0dcc0b546818d0201ba39ec06f0e791ec61a9834f157d1e9615080288d631d1434081d9287e062c358873c8d571aac0c54173892a05ca3c3c6250c3e00b23c2c30d0d0a2e5a336c66d079d003e0078c6a8eeb49144028d128d970df436545f78bee0cfc3c347658a5e1d923b7c50b0a964a5441a476b8f2e49023b2c52b16e11d3e2428ba68e6314dc8ad47098e124b52354c6570d5220b4398473b8a7237f22dac37f0b69003e6c48e971ae10026004800e8e6700243b2456b801215aa398c00910551cb6004876e8e4300243b5471f86fe0df459b470b8f0203ac10b46cd8d9a2dfa371c8051ae11b3663688051ae51b2e1bd8c328d4b18f439685bf08d518ce26b8d728bef380436545db9966126c57f45b586f62d3a1aec35d0e2515a63ea8cea8acb0a6c42145618a7235ba2a4cc6d10023082283c7a30f4a1f1c3f3946c89cf0dcc0e244db83c20a1c8bb42478c1a0b440db82468837533c97c436786d6071c14d836687931fdc85343c7863e0bf21e2c38106a23a5c142923a87870c44369433388ee18fca8a41e986fe0a14a83880483af075ca0f88f883430a6c1828e8e82ef144c3ca88852ada2e820b9c115254d05a628d80af22c900262ed84d700122982067c5cf0d99021636381410ca500260bb808514ce00240b9871f13fe05040b489c5214e26aa042c17307860f143a2877129961ac436691fa801b1e5441d88850bc23b142a540098fee1e5c28385db034248e408586d70a1a13344ed8009001a0874533400d8dc6293428e84da8013141c2ed850d099a1fd40ae83c9078e1c043f7852b1452159436b85690bb6141c26686e30ac21fdc3cb850d13b6221c3dc866f10d221cc3528789078e0f243fa815d0e021fbc29581a1247205cc042800d00121acc4ff8189019e15240ab909101ee3e5a0d0c169138905ce04288fa82d305a404285db033218cc26b85f682d302143718199120d02160b48701010a299a0b4c5db099a0214283815d078e0f242ed850d0a5e1fb44468169094a19943dc8a4d0922106c41e92a702e505a6283815d0bb614bc28683c70792139c3cf8169010a042c0d09239099a135c2da8a7282e7287453a8a3a82d302142ed852f0dc6141c286815d07920f1c53e870106c2068427387ed0836042c3cf888d107a05cc3dc87150a96025c76286650c1a11cc75f8a22810b1c7c248851d02d205dc2a08593297e0ccc392867b03d21cec4ae808483d3002c0f484c08667150419683330e8252dc12d45938a82124428e87050e424a64346832d0666096ca5a874082ef1b8c53641698b260e940be850702d205dc0d245938dc6164c38589cb0e9229e2397c10b09491c7e2ed84cd14851c2e26b85da8dc7176c26b8a610e16176c283850d0dc61e7c4ed84cd14862654508871b8d163d22385c5db0a5a141c28683c9078e52a441e854b08ee28ca37fc51d00661c82372c68b22a51b8e28385db0a1a05741e483c70e0614b427346cda54a4b7c03884ca8d730a8c70846a38d6e1ab401646998216087234ac3030da50686283815d07920f1c0d0466980f64ec2330c37f2a65196e24b8e34810b1c1c3a08913065a021428286052531194e24885450989192e1b895708c77150c03181928b670894111941c8aeb2894a15450782ee295446285070c7615d42d98a668aeb18ec2838a67099a1a0ca3c8a431f7a3d242ba4643890e114627684508aeb14b43818a11146626544e285090aea29d231dc4d714c118ce26688f48aeb0f241e386328a0f141c2ba4633907621143f7877b064a5502308c3550a164a140f645078a161c041e483c702be14bc3f787f502b6141a2fbc74d1201176e0bb8a548bb304743d845d380c652e22e1c62924d916d6526874d139d16ceaaa874514d9164e3a9874513a5035e06d80d700511626314906e8aeb065447d42758a3a09d2293c5450555141e0ce89c488b30c1c22c417782ee068c4e243cba90211946d841a19e8e144c9794177879606840bb850713ae066c0cf848911d222dc1bf84d306a60eac4f287f50fee) (ReplayFast.packedGroup 6 0x4b3239cc37d050e2e3458f83550d4a20f442288870ef650ac38995410c1a199432a8b488d4b1a642a543378cb2026c19b850916e614ac53a88450ef623f459443378cb2026c19b86998a562dca19bc5090a9621143bd837d11a6550432e874529260cdc58f8b4906261a144b4465d89ae2e2a10fc36b12c6087c3b5465986663122237c7371e9a0792199c09b1a161424199854b107649145af8377900a345a199c52b0a5e2d6210fc1c7063906be5f98adb1456344204dc699043e026c0d7833318ba316c49183810a5a152c26b884518b21decaa090a7183e12c4617433386fa0ccc6ac8d57101214b42858287050a152c26b8bbb17fa20f44228d55110e1deca158eb72a821834332865519390cce295833306ee152c2858c03078a35b21bbc83b108a22443bd8e9711fa3012199c52b06fa0ccc2a5883b107a2114448877b1d2e234caa08d6d178232940ca81c712c62bc2199c19515dd06be04d8699043e06bc62d892318a614ac2a588450ef6429c0428c2e835f026c34c821f035e354c29583770a160d5419943778a560df42a18c0306a20a1447e895125e21fd4359893109be20744be433386fa4bc41428bfe835f026c34c821f032a25ec1be854302c62bbc0d7852b15d2292426b8c9d1aaa0dac24886b3299624c434584c10b9a1ce49d888c3094906be577837d0a9621143bd8e4f1ac906b6142861704c1026e10f8699032a12ac237809b035a1ee4284852b14ea20f444381af157220d454e41af8a1214ac53a883d110e1e5c41d881d112210d4432923917be2f74494810d2a2a538ca5486a5285618e432e829912dd06b60d6898115f22bec5508285101106b61be8aa909ae1424295833314ea4bc442282850ef6306c60c90a711c22faa04dc46f0a12236c4bf85090a5629d4422877b01362ae450f8aba813714242958a75108a1dec41e88870f2e20ec21a822f095605741a992392a26276c085810d0136261c380942b1d6e429c3f7860f0cb20a640d681af0fd222a461e8c2b02823ddc47980db06ed261e4548c8291b714241be898711b62be457d88090a5a135c143854b15ee2a4441e8845110e1deca158eb72a82183433286551579236e1be850911b6152c2968d7c930f0df4284852b066629d441e8845110e1dec4699541262e2c5c54d8ac528563adc26b860d0cca195458a482186d61daa3dccbd918ca28ac558446f88de31844118af506fa14241a98a4926321fdc3cb9239021652b4655446f8a1214ac53a883b103a11bc422877b0f722084483c3cf186d208655c90a715591ee6284852b14ea21143bd837d07560d541a98b0e8d3306543dc821f0d3220846298aaf0a5614342a588450ef6241a410c82109ae2124576482190421434295854b1076224474b8d6693070d449f449818a12218c4bc8c0a8d331a64410497f9562319c4bcc52d0042152a410c84910451a663dc821f0a1214ac53a883d0f2e20844bc8699156d25e6284852b14ea20f43cb833316221a6634c9238904314242958a75107a1e5c2a3876110422adc4ed84d71066309a410c5090a5629d4422877b06fa0ccc26b883310411ee63dc88f51045236e42283531b51208e26b8d788f731ee447a896c8b0b161442247b98a1214ac53a883b103a11bc422877b107a1e5c0ca821f0f72208c46d8aad153a244e1a88ec291b721941e78bd490471ee4284852b14ea21143bd821f06fa550447a84d70a3a208c95c8cbe904712440b1894d0c0a52fc31747b98a1214ac53a883b103a11bc422877b107a1e5c0ca821f10461ee446d835313b63b0c60e48db955a55a455547b98a8e1ee2411c21f11ea0654295850914ea21143bd883b103a11bc2a3837d2a82135c3dc8ac3079e32223dcc51d104623d4489421f832a087c68b4377910e2e843068963007e0dac0e888da843f31244b889791a161b5c68784ab04ba0ddc38084350a5629d441d883d11221e5c4438e9715b605745d087b91e8e276c3f786130cb2043410f437786ee34b212ec4350a56150c35989310c6e29d441d881d04b925f631b825d88d60f6c12e497b874202c405380e70c7511be2a18eb31eee18dc237497992f2342a4bbc3a112ed25e6624897111ea193c2848d1712f225ec6939575199d25ee0a08f7701de03ac8888155200d25e631f8d2692ef05044b9c6c70c4d25c626b8d2286ef0e2c1bb48fd86a223f24b7c6130ad511be062846e9013142c404496d89ae358a4b5c50b0a122542344c6790d1200b2089c11301851dae443876a92cf080c89d495592aa000a3b5d44d0ed523c6016878711e11ade35b85d092cb08140fc919c92bf08140ff917082a3054487f40e581ca28024aecd7918f218fc6cd4949929217ca237c52b08dd2556a9d895492b3169c16b4335866a0d946f783c092af0e5412d4955a2f207dc8e0427f8c9e376413f495189ae35a24a7c71d0c3e507215ec2bd04a525363838dc892971244930494987ca171c26349478a823aca4a2c2230129198e01983e50bce10b224bc4970cc51b0678188f68cc71b0433148f7842e23dc108494388261f6a4a0d181239a07dc89d493fa2e6130207dc56d01f51ede0b287b6926f506412b4935838e38dc92f49339f1607ec7c3492b84b216a412946218e1218823b4c1430ed1248e285850918b5248614981110561247620e84111fe1)))) (q (q (ReplayFast.packedGroup 6 0x232c3e0924525f22284185937716211f0644287c091971d341c88221162214bca06883b0f0a2bd210cca2b04322ca410c874d12460d9493c883d043220763c28b7284330d84515874d072214bc40e8c17001a503410c833f17ce231e1858e82801b0d84284800c903b14bc3a6836524f24dbc41e87851af91ee604d84d70f711f0641a8aa48f731ee42848365076248cc2a5883d24f22c323dccb0d1456304a237c2651f9d0cd630b8d9c84cf15041ca873f0d861af413384f10f8211bc3c38225066919ce67d867318311a4e0888123274d19ce33992f885fb1a4c252409b8f720bf404d881d10971d346b3481d85fa25b23dcc2fd18ae0bf404d87b905fa1c5c6a947b983322daa17ec7b908ee31843dc8477013620743a68d7d103a1ee423b88c7013635ec0cc847716e60bf44f988ca85fb0e2c29687a31d92060c671812305f9207646d87b98f72207448b809a8f73026c425874d103a06643dc49238a5614b45bc47b98a122e3c1c587b91669230e5c688351651207646189230a1214bc2a5883d1076491440e92f9186d207604d874d0f2e0e3c185819d103a309424d8ab6903b0a6c7418c7c898f2074922815f086a11ac1ed84c1098e123409187ef064e060a491c5090a5e152c41d924501360e2440281830246230c97c8ce305fb1aec18582fc918705f4461492189ae2dd248bc1991675242e26a8b30920b13545b348f381f201d401f41d58d26047c0ea48ef89aa053a470c4d516c5237e168860d000e092a463c09b28f2231c46dc4771045232e0ce8af4918f026ca3c884b9096230e26b85091185231657a8ab70c7e2c42461c3b10a9620ec9228b8b1af2201463c48558a561e12425c1990135190e28d8642895b0dbc256482d8e0223ba012c5a9004920ae28688c68f0b142453a457b877e15ea351c35912410b2616486a28d031d14340473986fe242a35cc6af0d71140e1cb850283870e5c0e146a586c221520f1c35303c5184e1bf89168c1f0df41bf8b3c8bc70df41c0837f168111ee2978dfd069e176465f422b86fa0dfc59d405986f6016204dc09b045611ea26fc9f3079108ae1158d530c1e08ac26f85e318ae359443c88048c1f08ac6a9822b0c26183c5b58c570e2e1a946b345e38456184c5b5422b8c1e137c309809b0456178c21d46598c6e456a2f1c50908ee31846bd83550bc635f442592931d6e338c33286bb0922232c09190d08bc70d541bf852f13fe048c48b443b88ee2dca115c60f013611dc30984df0d4a24145b98d7d18c214bc32c8af50a4a0dd42f18c0711fa1fd492288df246e36c41f38491043a4bb408d81150246031401494bf014a10ec115862e8bc70dd4292882d0bc60d3c2ec8caa8bc735f4327929319c612443f292ed0d72178c3c383e50ba1196628483531492218c9498cab180e231c67188d30f09184e32c861309be183c6b28739032a2baa39cc50b18ae0df45248ca109621a2c66d90a70fee1e5c354c72f2471196630984df032a183c6a9852b11ea359c62b8aeb0c7e19561a9915a8c270654309809b09be11dc57a8c611af60d4c4f9837d2735184e424860f8136135c91945b982224e9a02bc36f00ae1c9226fc09b0667342c0c0c4771a2d026e04d84ab03020ccc32c84df1246195439c852f06fe152c41d883d108a4914443877b25f25504415951529c616e446186d71f7a30a44a98c1f28563adc30786130d51230e0c083330cb2137c04d89230e7220ac297854b108a1dec50f84d718fd20ae491852f0a9621143bd815b19051ce64918b412a9a2cfa32ac9230caa248c5a0897915051956297854b108a1deca94815b1571137e32c833309be195439c850918ad1ce61bf852f0a9621143bd95410bb2309232ac09b2711137e32c83330302026c5998b410a120e04296854b108a1decaa08b2d09be176454144df91522d02199c18101360ccc26f86550e2e14246a946558a122daa26fc5091acd0cce199837d0e72026c26f852d2a2a152c31f883b108a1dec32a852d0a9621143bd9541168a3ef4296854b108a1dec4548a849013071c1898e688f0b1e145e247b98c7e2dca39cc18101361ce43dc850910121c5c26b8d549013142426b8b6c8f73142426b8d6a8e730ccc26f809b0a5a152c422877b1076197432ac47d0641137e199818101362e3ca6e8337819635f20c0c659066e14bc1bf87390302248c2a5883b108a49143bd818302461f54aa084df02b630ec4528c2889bf056c2a387911875060639c83370cb2150440487b90d66195426f850b092227fc09184c11aae0f6c06581808cab0dfc297854b107620f44229245110e1dec0c187d511fa5504469812310560d54a1587130c1a19945ff8bbf0caa3282415ccdd114a328a3dcc73912d61ee2404c5090f73196419b837f0a5e152c41d92450306048c422877b29ba032c39c88d30f721b1c1cd880906aa152c422877b2631202641588c5178d1ee6297854b107649143ea88450ef65374065815b19c91ce6352896d0e72196419b852f0a12152c41d92450faa30dc363839b06fe14bc284854b108a1decaa0883b248a060c091862718491ce642483370cb21424a6e80cb10450cde04d8b6b01360cdc59d46a58e8a524c19687f0866f196404d83370d4906b61be81ac8d4b0df43528b8d035a2ca2352c65d0a121ce45c686a525de) (q (ReplayFast.packedGroup 6 0x491419284ab81564a4c5b5445b844202d41b882590c1a248c14c8b231ac90c9e1a8834f17c50c9666f87d516dd0a661bd837f169508fe1bf8dfc80430244575809b064a09740c080910042212421d850d01be3ddc6b28bff1ace016414c8e250c8a191c3449533164608fc39781ba8533328402c8a48804309741a9832501360e7406f8f77030202442968327109214b428683530042152c1c084ab141a35945ff8cdb214e1fd43fb819722b62c8c448810d0bfe18546a995210c7a116c350856b053252a22c2c7b702410976048825d1a15137e04c8894893301641d543278cb24aa2192c25d2711099e3a98f3484bb06640488181109606740488b6b030214b404d809115d609743ca849b19420d8c1e183110d1651e45ff8d651e8e05dc085815302ae43ac7ea86e51ed20b4a12ec391248a503497c833f118e336a0c0c96d0123097426f80910136037c7bb8199032a11dc2848af519c606041a9837b1d86292442e87f71956301c4f982671af5097626f80910a12026c06f8f77032a097424c88f508762aa4192837b1d861fdc3fe88870fe6152c2958c0710ba0c9a192cbe7064a14ac3b78cf489330974048809b032a12642c284d71af214ac3c2883d0f2e2194586458581be06547bb84d718122a9c5f4852b0b0a1e1212ec62b0122066426f850904ba345a315c091033225c22fec48d0fdd17660a089c689bf024404d80df1eee06542ec85fd087618ac02c884909be2174a178b23161d137e5528c1509be2f9a315c09b012217f421d85d9032a18ac4248c17162228ac6ce462b8a12545431b82ec8bfb02440cc818101220664693809b012210ec0ca81990a1214b42a5883d0f2e17f44328ad68bfb06645f745d98122026c06f819503323ddc4b8849900b2176426b885d1619176626b8c128933026c048843b873a0cce06f9322864f20d457c432599ca28ac5634143810e03e2089c83d10a90296292837502c20e7c2a087070d8e251c9af8645044e12643138143014a044a187c30f25fd092e59486171719046e1df937681270e5c99a40919056142404d83330122046c12585fd0876152c29589211c4a23245a6864504320dec049424b82360244199882b013621143bd824b064a38944648645064e08661b880b524da08643154325908a1dec19243278156244c59443258e7255047de8b4884970ccc32e421986e2088405a892a817708843ce40918666024434c881c81272ddc59386171f7a15d45a24091823621143bd883d110e20ec199882b02c2142404d80bb0e0a149410c835116e60eac9f4852b086a0c941938b8f0fde15044a3848d0a0a1914048843d01261e0210cc4c7165102ee461839702c20dc411080b50f3a49b446780bb0495046e199821916bd045608d811508f7036406e8028866720ac10c852f066617643c284d701564be41c292450fea345caa0847b1f7a32aa23dc52f25f249143fa90a7070a11ec6cc45d9866614bc415883b248a4be405543338a5e20ac0b085090136151c1cb833306fe1e943c2854b09aa1f043eb94af180e22ec24885d90a3e1a0c10e87b906a21c141ba86b9195623740858bc52a8206e403d94bf0fee04c43ef8291055922ee6bd8c071f7a185c2ba8caa8faf131c49147a586660dfc297809b10762114922877b246e0614aa08123018a233c3d286bb2a5e181c5f2906705122ea23d2c09b105614bc199837f107649140c280c5119e48dc091839702c208642a387a506ea1f5c14d911d00ae25cc3b047d786660dfc422877b2a821f4e26b8cbe81ff03fc3c047a58a5e0dfc41d9245030a0314467883d110e151c3b184a902da22ea199c82b066608643d28525102d1ee61868087275d1e9629787a50f71015e292947700f6015a3d2c09b107605b41ba85250e0a0e5c0b084911a4e251c4a68645012210f404985b10695131e1cb81610442233c1a680bb8176036406e87a4866714bc415821901361f5c3e9891710761aec29785090666345c49188ff1a5a15047128637098d248e1b88221016a49b4495862b0c06504a3e9c52f0432026c3e989178f0a345a3e9c7d310751f5e41582190136151c3b184a90f8220ec41e88870fae026c3e9c7d30a5e0ccc69288ff8ede2fba45dc4d71b3e20d460c47d7872e058469688bb106a2fcc11087d705921e72415c2192711181e18390d68bfb248c40e425b86a620ac49e404d873e1504a45864504b61cfc35e864704420dcc133878711fe0132133c373073e088413384f1000e183491e872904f2074c33e818a84cf0e7c11085fd247a074c3034219833a099c10c809b122e51e45c649178e9a245ca3c8d9c922f245ca3c8b0e922f51e4297839110464914a0692f9067e231c67a48238a121e544ed886519820f0c60a42678cba099c339c4d71619099e10c809b1046099c48b88cb09ae14bc1d18672922f232ca9f88db89ae366a133c09b11b6245c26b85091252276c133812924661e82133ccfb19121d2413349298a5e1e5492292f919e5245e04d88db0a12135c919858119f1236e11083650722142434a88cb2a7e233c06e82b7069a0a44150803f04a606dc9938cc29197135c6cc48238a5e0e4428487c1107620f49228891281a1e5c97c92bf108e08844ed886502461a5c5f289d917cd1f0629787b98f0a208a10cc7b901360864545874d0a5e) (ReplayFast.packedGroup 6 0xd3c3e5cc730f8305f43b48d768f5b0a1460847ab869e1da6484876886532c2c38b8af2848f0a44194836f048e1c8a3d2c7cb07551e161c094bc8eeb2e0c358cc730e2e35da274c74509d11a0606c802889d30e7c35884e929161cfc32286808e1308841cf8373119e039c06e83e112561c240c593548edf138c0c1476ba5b220cc65c4769927a0eac1be8b388ecf3c2c32e85f28ebb31cc4318d208e870c1416841c586de0712397c531086a11d4a7045fd8a76057c38185fd11011ca6a11815a87530df414383a88dc70d8440846cb8ef620b235cc7ab10591a860e3925f126a39ac472447d88fa1fd234ed25b05651a6605187428cf31444a89466d8d3a19b232ec3730c4a168c394463d8a22065a319d1fd08264012315d25f01e2381a2edc7191b6e1e1a2cbc221072e20322c0ce3112c115a645992008acb173413d45098862172421444b38022038a256c937067e2562255c66703c50dc609186c709dd0bd635982dc8433048c277418785ea165a0bdc51d0d224b6a006c4cd001a00846ad4113844e00a205dc3070ac900360c38195004200340c384ad017613340bd883d110e12ac3178d868177061c0ca8187095a044c00680210cba02ea0bdc7650b0102ee26680b506e214243b28581107620f4922888702f631ac10c926d0c8a1834a1584b30e0e0e6c35a88cf01ba02ea0bdc7650b0220ec922817a8a932ca41448b1e896715a45c044ad8042159a23bc3051e650cce635817b8dc62df205dd2dd09d208841b880b5017603640bd804f0f6e00a20c3c187004209762668afe830f061c01084cd181a21943cb825c83db0e8413b4187804200340c384cd0cba135c6c241878226003401084cd030d070e1be9540830f061c0e183a1066607b212ec83d0cf107b66b8852b0f0a20f44228797110e1dec3158d870a1207b4a1585db10122f2a0c3c1c307420ccc0e181870a120974295863284bb152c41e88450ef6097472784d71b150976443837d0d962acc63785490c0e258a0e1caff04b62df20c3c4771ae1044e0c3802104ba070c2668bed032a2b5408988648387097400681c3096618f48398970823b0a6c08e8dc50eba0c14256463d84ba4e220e1c25d030e00842668b5b17da070c68e425d833213342598187001a0a640068021033a0d8c12e87650b0220f43cb888727e218f44328835160518f626b8c0e89671334259462f86ea1fc228fc3f526fd12ce01084b3033a34620e1c52f038512ce01084b3033218ba259c021099a1d946b8863d0f0908761898934830f08740c3851f09651a268b38dd88a3f067426681990a3d19e642a8d708a3f0034010825d05331d24419425d85322df20c3c21d00420974266862f032a14240c3851e8cbb1d143f2425d843a0084266819d03321d9412e42998a5e0a6210ec21d09651966111829b0d220b5c08f81170322035c26546078e0e0dac616822307360a6c0b18e6f03a6074405181910c4d0876266821d06060034010819d1426066432c8021107a0dac57f876b1b0d087610e87d70c0d18be26685090c5e044e3cb81131a2518f641e87970bb5087600680210c0e06742668c45043a14bc31e87751075181e00680210c0e13340cc8d188c0f133430386598eca18f63c286331a260d949f846078a1220f43cb862f06ca4fc426b86068c5f2b544ed8c8e8c0f1ffc58045838bc65502193c07d28cd0036006832688b70a6c1cc8163069a088c1b58e6f08b5116624d8b10801b133422c800d0a5a00842c18983181917fe18392da88b317fc006802108b2133499b852d0c0e160e2c187fc8c0f33a41e78afe88b3181c2ff800d0042133499b84588c57234c6354459874a151c31787f70c561e5c3b084590ece2bfa317c8a915fd181e2ff800d0042133499b852d0a12181c3fb87fd0fe6152c6c389f315fd18ae3fa88912a421a5c2b383070f5918560ca8b908c0f0e0445483ab06aa2c0a2ffc00d00421334659852d280a1ff426685838fe616063c28d7083730d3c14481b925c20ca415644598d0a11622b5d479197d147e5ad85811995003600684b380420a02006c19d001912ae41a8c0c801b0034193445b860e1a1473692d100ce06448b1432780420c962668d88801b00840068281899a3462006c4cd15fe0664296800d04bb2df41408298801b066400681990a5a2df42b3828104b900361c7815d0a5a1c0c5be8c6b071a159c1408d87001a0d849228891118e36c4a40829126110a6667492f9248a361c0068afe850351e42b3425d86164ddc0068822843b06545ad41c38ede061e23b8d12830301fc07c413b89661fba04dc5290a5635d2048c7f502ee419a010c1810042026c0488e250922147c0c3849e81230a6404d8021032a060412e809103860874602835102750876048802104ba060414c821d1f7a0c9a10ec0910042097404d81950532060425581c383860dd429283970922087497686b900f652fc31783470c06045414041c39ace06545b58119064a063e0d39404827704ec5b78cdf0a5e37f209dc38106fe2dba08cc6bb072e05841b6830703860a6c33c86070ed24474016813b031e3f6c08c802905a2089c1644325832a328c5a1816d0b050a6604d8021032a060414c88c91c4a191410c42998136008412e809108b6131c14c834f012200840c08fbd19410a6614c83ab0fea))) (q (ReplayFast.packedGroup 6 0x8cc14a880b0cca09140768b46852b009c05a80c304420e7c11ac11504ed08ce0b08373190a0d3c1d582450fee19943ef880b055a0a443fc40a5814a348210dc505129e1822052ccb9014a08cc11a40a5852a08cc01380b50186042c0ca834f1c0655043fb87df014a0e1c332891b0e8a086c3e082b2814b02945a842b398ee4a4c61a429584660a5411ace0304690a5610d8027046602d4061810b069e380caa087f50fee1f8c3ef80a5070e20e436d8d8e85070dfc23e9540848b0d3c34e83aa8467348412282330702086c11a42458d6208ca11acd5d197213dc58342338466009c1b987f11b2508ce6908d5d18e632e41be823309ee086c58342339a42363c119837f046a091455a84f71845091665c837f02fa0d3c3b484f715e508ce2698d7f0a4a05841198541128e1b1c24894b70c9a1734260423582fa354464f87ab18a908ce65e8c77069e1f020d9c0d9294906165448877161103b665d88291979015e0578452804f009c6c980571a4206140d980ed00ae348414d830302f506ce0138d9300ae348411a818599da06645c19479023720a46c740ed80ae348411980ed19da32e40138d9300ae091469040ed80ae34841c78295179a32e460880271b260da40ce8199160e2e0c088838d0a76134c6bf851d01da31cc08d8725290619942d3867b28fe1f749228183030a048c0628781118206cc1a3411b979a046c3ca87dd10ca51fc6ae86651e9103b614180ec852b015c6908cb9004e364c11a8ced048b21dc0cc8b82846b015c69080271b2606645c1939f0d61009e02b8d21004e08cea3c8d8e804f015c690874910661b5c01380571a42284c18d953f0379009e02b8d21072a1d241b493d1004e06646768d8f17061dac1d18d7e842b31dc67881e117a106e61b790690d224ae445182ed256e21f40c541b38d920c020d3c1112175047661a8c2310ee31d206ac81306060a6c1b486912572454c96892b7020244cc340827a80c71f5467387a30fbe1a8a02bc0571aba304406a8063023a2e0c0ca8b0719da364c29083a5034e32e41e787f5112220cc4208761102e35fa0d3cced032a2c1c6c98293042a05741c0870306a222a41f987f504661fa208ec06319da035460889271b25018e06a8d930702018c02b8d5d0a42304408e80df032a35dc7bb8b071afe1de46c782eb179a0a2483387f70f9a1f7c3418235179a14dc60883510e1a32e4a4c8111055a06e415982950b2a19ac436915b10b218e430c411d9706545c08e80d51b260e0465c954101aa364c0d3806281ab018c608835100ae35740508d8f01aa33b41228b8301be06542658b0702460e9c65c81b303790e9e1a88ec30fea1fdc3f187df0bb108561bd8351074e08543fb42459aee14e411f40d580ae357403180a11b1e035421f8b8281ab30440318d770a720d44728837f1afe1b1c49e86130fea048c92287830fdd018e0318d771b2631cc1e28c1080c703546768c1118e61eb41be835100ae357429087050bfe2e0c0b181950a8a2c1c47e87f70f9a085465c836f10b64ae44518d8f0c1a187426982451afe025c83a81e50872112c32984e100c503566088c7301aa35dc1e28d9281ab03545c193b31b1e02140de45ff9c7e23f206acc1118e61eb41be80d51c7a31ca2ecc6a30db649921f1c4a502160f8c04b8642842b057410a4143890e050a2c8c6911e91158607380ef0d9e13862908691023e3a4a175c0df0f02532417682292505090e26884d31a8508d614d85fe842b04441498234836706cc30e86231202079433e865a83671484a918c4d03661a3c32382148483042c92442358fbe1e5c0b8816f055a0ac42708241046a090a123c5350ac102861cf8745202e091c050832f05d6062c0bc802c85d71d1433a92e2848f15dc323873c847b187431180a28343032c4cf405798220d440d08b0710ca1e5c3fb80571d8633b202bc057182206845838591047a364c1c08861179a1ee42ec8d4109a235fa11ec8650f2e1fdc3cd87cf0f2a1f8c04f83510e8a4ecc11e877119da01646bf8697025a0bac926886119722f343428313048d16466088b0710ca1e5c3fb8795248a2e0c1bf878f1afe08f46c98ec9257e33b409186bb2a5e21845e6423d919223f463941a18342086e0ca8b82834330441a880570c5e364c0d0929319d9068602b862f034103b60768d768343364c1ba8525182208f4342954905360c1c0d0860d05a231cc0db87ad043623f449d92e0847b364c29d837f18220d4465c93eb2a82456c3098d7f0fea18dc09186bb248a36c4062823d06a21f2a0d0c29b0d0a0c1c0d092da89c71fd427194e680af1644676837b1822015c5c1819510ba2c1a049cb3901262d1a2c8c057074a30446c78b83032a2c1c3ae843f81be3ddc0dec4d31afd015e02b837f182233b41a8873b1aed02960be8c350ed2338202bc1bd06fe0e9421f80a50ec230446bb8d9319720f141b7829b10ba31cc583839702c2447402b40a5837a0dfc21f8c111aee32e41a883ab1ca221743fa8d7f160e4914052880518e506f61d2817d0b2206f41a7837f07561fd492288a11cae35da3eacce71cae35ba0dec7d5072e0e9421f87d70ec206f4a3b891b0cf601ec2d38033068e180c13c47d78faa1f5c363837f069e0eac3fa92451aee14e43098185024603143f7c39701fd1f5e9f58d7e8fab) (q (ReplayFast.packedGroup 6 0x53a0d3c195162103b600680ed064a1c6c6cd41898d16043624a811727c103b6076810d032a00340c483550a160df457a8e970c7e225459a8191910e063e239835c83132c4c00680b915f23a5c44d877b11a62a64345821c821b003407683530172193c44f810d031e235a086c353030a35e4086889d022e047c0c440d78ee6035a0c7c4cd08b9061631f88d681db06540c2800d031e03b4588418f954e133438d8aa2830b2aa40c28c1711ae18fc603418581da06146cd40ed878a03b46bd418586fa0a140a1c1bb026b042ca5640ed835a03b208ec88706b9046e3579392821b1a2c83e40ed86fa23f414287f50ffa070413088910fe61654285852d1d2e54842a5865709aa19bc4ef886c81b7057c094850702fe0994131947a817f0dfc6fd40ad9cce3a0a049c38928a1023e49981f9040a40ca034d2fd086e114c8ae864280c7018c7df916f03fa449a031c06303ee080c7e84063a33607d4807404f809e2474319404f8816105c20c8ff2809b01cc0a34039802612ca017c08300fe00a2013c027007218a495c802f0332009c01c802f0b760efc0138039005e0dcc05c862924da51bc780864f033a018c02681a701262a22026c027005e00e405c86290a42552caae819d07d612749d6804f0b1218c424380f725221b0427a84c30099018e6548c23168e1c5c65e402f804e00e4314837325da009c01c802f0ec216ea017c027007218a495c8063005e15141d080270072023c11283eb06e602e4314926d0b761d140198f0b014a0c7c8d4906f090e3682031c02706e600e405c83eb0c5200bc2dd874504ae16ac0478223044a0e8405f80630632064405188e280c7009c01c85450742023c11283eb00663c2c03180f7042d018e01385890071013612183d91b0100be01380390b760fac2178027007216ec3a28027007202e4314802f1d4e0132017c027007200bc026c8bd034900be01380390c5202e41f5808f06720894111802f063200cc0d280c3008a01f4948821709ea3c2a017c027007202e43148257039606dc0478223044a0ce419f80bf06e60fac332926d014600cc0c683010412082c091802f028602b407c8fa9034a11cc2e880c30c6e042c9488433009a018c1be82451971018e5ae8d15048e093a026cc231672311c1a782470c2500e601380630876018c0cc804d106601a4013804d00c600e422d80a50d0a06543a2851d1092036c67684a3092a03b4086811a80ab015484c81551f39046e855815302ae438476f8fc281db2eac54a8bd101da2f2206dc02700c60654034804d0072116c05287451092042c06d874500c6065469092310fea1fdc4488797023621046bf411b9616081c6b0410d842a078472c8c4718d203b61a9878481b733345658cd90c7a33c201cc04d007220ca05ac0b11be100e6026869100d20294076831d0ec2018c2a2949d004e06548bb851d0ece46a46d083f5009a4ae405a829f0f0e0a740d582a70e1a46bc06d81d104a20ae481b80d7215e163c01c9079011a017c086863704e62b746e885cf234d043618e80a5235a2c1c9bd810d23621cb432b88710ce1036e03480630ec203b4052831d22ee1514a4e8027032a01341b987050ff60b4471b86d90f6e392c38e803f012e1d9c06d83cd20f22eac54a8ba3177a09c434d40ed804e0dcc026876100c6181c3828659185901a6013804d06e61c140e380690d0a0c4c7ba8e372a3e1edc08e4069809a20cc013804d00c6058c1b98761293a151495c8069049a3804076862a80d34ae4348851d0a8a071c1b9925f067e0b5c08f8117084a01a47038f0b0bb503b6785878680c70134419806301da1d4c3a48b8319da046c6c9411d90661fb4193803e81db009c026829b00c60c0c1c780b586e61a4446f92b8814b348463982871799024e1948ab480c706940269337004d0136052819928f2029401380b506e6024c0318c8519762d1c4148cbd0e920134658869f026a0a4413a84f90ff1018e0318093014a02d41c88027044206740768185023a063c6af8b850a224e8c997418f90ee2e0a0c2c0a5016a0e440138221033a36546b08cf109a61444149818f1b05047666c8b510a22503499740ed959606145854063812602d401380a5033a1d24026811d0466018c6af8cef01da3602031c247052a4b6420d86db00c50a562698ce6823b2c245658a8925b22bf2049c0a5016a0e44013822104be0dcc38288cf0e12037415b811d01263b6c65e411d804e02940ce80b50e120e4411088cf01ba0adc1a6829106e6165c01f8253036e0a5476d8a89023a2da214acb0b1ac204762889326816b0294a3c80b481db14441c2954e816b32e407680a5033a02d40cc8295023a0ab46c7411d823a2ce2156cced06b20ba443b879529aa2da205ac0ed016a02940ce8c77161635846788f730a2206641498b0b06b22e244ed81290f2a49143b782e6852b061456540b5814a0e8c05a4233970a134c5bd40ed814a06643ba80ed1b2506f60088120831f276c3cc87e102220d6401383730e0a4c9c15881b70cca094c28e80b10b0a4922076c0a52a7e02d60de8d8e814b348405a80a5034a10ec01340b5814a03b40138195098e063c65c8027016a08843ce81b70186042c1a78293055a1f7c998418f89d232145a8818f19e103b601380a504421e740db8195098e383405a80c30216) (ReplayFast.packedGroup 6 0x66406f868b0dae0e740be816304be1c34382836f10664ae43f888a30c3a062437486f304e24f1c418811329da0d2c012802d29de16bc085809b01a601d407b807f026e133469c84791ae104de4aa84d50279034e0918edf085a04dc2268985027a107c03189551eae157c7e6886910d61e2442880d308c241948aa413d899a2eba09bc42d01f211cc09b409b8a5a026a09bc1370a96143426684d515c104de41e883f0f2e1e4c0ac8e31099a07dc91c8ae081c30a9c0768021027206540cc80df0d160e742a3824103b604dc09e84cb03da37dc11980e107de38a40c581bb1d3a525c96540e1873a1a2c06f82410a3603840148495022e129a070d49701c206ec0c58737271908ce15380ed04ee0cc415c94fb05a63edc76f810b1e961cd454b88d517e205c43cb883d0a9611cc5d3413d873a1a2c06f8241026e076c09c81990ebe08cc9e3839d0d16037c120813d022e4f0c169413d81be04f4a4b8246827b0e740b1911d05a60b441648227005201f4192413781be0a6c09b813d048f091c0144233852a27a419f83310465076e1ce868b01be09040b1870506de4ae43f888a303124f1c0ed834b044e00a403e80e106364aca120c2b304ed04e61208138846738cc14f82330ded0c9607086490637179410b430fa22612bc90d42eda55a4f9a175cae11cee34f2174c34704f10b9e078877c8453037c1ce82ed04ee1714114864885af0b5c4af8f3e85af47344b38fe0827f3cdc4b2884d239904e606f839d1f1a04fc09c863b048f02bc123415182a23fb215cc33f06620a7a159c33f06624b42156d2871ce10a7ea858e32852b4d5c37c425188f22f120edc1db04a109fe8e4916d210109d602493ca8227044c13b42738bce17b4016427184e209ea0dcc18b092606e20f6c33f03d909860c582788373409ca95818a80430664010402b86c60c3a010c00d005606e401082a701da10ec13080df073a0bb4138c27724fe49f42e6834684c309c40788261085234ea138c26100d234ea010c2a701da037c1ce80211f1a04fc09c80af048e090431d4267a6c207ba131c22106d6201a0dcc02b054e03b42a387630372159a130c4871a75094671b82768373037c265877107de191401084bb12220792015c00d0a8e00ac15381b901d9033e03980ce848f089c56f424189224ac2049c6b9012508ce2b8856d0da903b626680ec842b4cdc0d240ed81da085400682330482361c121c4d5039634e2120c1f90acd08ce0ce8afe843b2c4438b8af4842b03b40ce821d00421c6c10a421d8042087426b871b1b3108762c88020842b135c47d8b0c84132dcc31f8b8e84071c5c67e41fd900a2bd20facb6308f22dca0e0cc2503fa03b400681f9033a13340fa81c1156507f626b8c7881db0064006941b2711006600c80ed033231220fcc52104cd03b60cc80ed003232420a1c3cd20a63d2a067c0cf26423742076c0ed0032050a0fbc4cd09aa06b63218cfe828706640fb814312ee535a0a1c1f7001a06642a381ad0ec6050ca6b41ad8a8a0e84383816307de1dc40d6868883ef06640fa828081af035c26541f58e3600320ddc1cf29f9061631f8d16829f3a5c57a40ed803203b40cc819515ad03b600c80ed001a053c0cc84cd0e363462076c0ed0032143400681850332349c1c5863f166a133423983b50e3634720c2c00d0a1a06640c2838b0c7e135c59a8d2908e60ed20c2c1991a4d053e2a38199005503b600c81991a2d00660768c2509ae0034076814f030a006465f4185830a03b40dd81e1899a32ca0ddc0ed11f633020a7c14f030b03b40ca8ac0829f0034076814f195607842668cb6829f03b40a7891f06a632b40c28cc4829f03b4286851b0922053c0f08cc5297606ea0f0c353030906ee2488cc719161b8c1e4414f91f632ba076c4d701d9050e383854302c6053c95c844b20e903b600680ed0286065455b414381da06ec0a18c79003207060e0848703c1050e63c868b02860c1c0fa870506de4ae44518c2d0c3a019c0c641f58d160e940a183070a8e1d7c476414382861aa20f0c4cd09aa313a0e0c4cd076a31ba0ddc0ed037612c463c41bb828648e4085916082871e5c3fb890681db135c076800d028611c400681430382159c0a181c1032a2c341be8521074a557c3488241037507061b786850e8a1c8c1f790690cd1050e006814306d60e8438383a502c6151c0e0876307de1dc42e581f50bed07060f081c10e36065412e41c1817207dc38d81c1050e13345e541c186fa06ec69b81c083ef0c4c35041e18e3605a62668d86828700340a183a50a8e1d8c0ca8d9906fa142c0fa8aa902d20784239955f25e107d61f7854507421c1c0b181ada0ea10dc13f4143801a06540a1871b035a07d455492cd0fee1ff444387f30a1607840c7c18f0a9507d60ca8b0e835b0a1455241438e3606b40a141e18a5214ac6b841ad835a072e24383b4835b13340d3c4d51a71050e1be8143050a30520b4c169029e06542668b0082d3053c0b44137826e1dca0b4c3b5099a362a0a7c5450e0e058c83a8439086e124448881e50ba62434457811f02d103b6076814f074a151c0d387610b7600320d3c8bf0019053e0a781a706fa0e942a38c17050a06ec0858833295a1d820a7c14f032a2a941e28af4829f053c60983c51af1053e006868506a60df446b84d507c6))))) (q (q (q (ReplayFast.packedGroup 6 0x88411a40d9801a0164317801701b1021602c800d010a005e359854102c21c1c2489075098210dc21c890d002e01142e694f727dd01a62438068810b01d4140407f82722d7a02cc4d700fe0214586850d04b613345248b8b00b2361203fc00d09ae01fc0ca8375016e4fbc45183b1010a0d3c0c88c13171635e49f5823f0c2607a46c280ab024631e41cd86c706020a8c4804191869e042c31483eb0b86199430782572a8206dc34e408589ae08ca02cc08500b105ce05b847303ea281c21c817316f90476503843902e501fe03f819509ae08a41ad807f00ea151c08e819104860dfc1bd879116a9090e00680b706b6142c1d585750ffa18343f983b10a9611cc22941918a16003403a854716c21e4466882a902521e8c0c887a0823b135c114835b0466034c121850b001a13342a58b7f08e624f408e87f6848721143bd815b171508ce03a8d22845301fc26b861500ea135c694834f0a8e14bc9f5823f0466362a0b9d16102e600bc400804481b3065406c8b8d27d6361a06cc0751a4901fe00680750a8e01fc26b82290ace085412180d901be132c25d824182c61504383907509da0904953424382c61504114850b001a1c1c042907504862924567828d0cca13b2121c37d1871090608586650c2108a6006807515b2133447d8d1a80ff01d42a3822909ae01fc58984cd1492362c1bd82338f2233e2114c07509ae34a210ac075271108261ca82330c8e27ba03ac075001a0aac2a082290142159a03ac00d04121d340ce80748413082401087d2841300340ce8209099a0854339423384420d94947953d0c4108a61148233001a03b4155854103c108ce1149479046608a4a3c8229001a133424d852705561e542a0924509ae1b32114c0ed04521f4c3a681e084530674266822904821d3457f4241845208ce0ce867284530664114874d09361e5492284cd066508a610484cd001a08569ae8214844f23ec6b9421591f63612104c4cd11961d346c3409382be024a0a3c06b028d080e075800483f3281c21b81b109d907de05c862906e649b20f6c4870af9076e1048b3a83ab35ec23c8d488377330c648866d190d050e0f88142837314e41274169861a05a20c9c0b104c503b615380ec8313199c15741879146121c28485f308610606427858c82f7185c6924169873e3b8a0a5c40f200104f63ca8797027a549a09fc203187d04f69228891079504ee35287f682730ddc62441179a9634cc38b8c5082273a5c6bd40e1829e2ada06ec467027503663b1877080ff142c2868b1280571c1c1cf8e6306d602e4015953d0ff100ae05c80a904c6038401440218a8e0a9c07680210056003410a836b04420e4436980b92a7a0af2015c00d283600aa020c6b50a0500ae020802b00eb05a4266824315fd018e2668b7c80571c6c0154041801a506c01581f900424e22015c00d0082008415380ed0a8e146ca0d81a5005601d42fc8d3b29e21244a7c806280eb0a9c07680410a8e0084a0d81a500ea0e441b183c1005602a4243807f02921dcc0178509086217cc2d185a1174d01d61cb836306060f02029c48703010106a0d85470692008415380ed034a014c03a829b077e0e441b180410a0611dc75a81bb030e035606e83e080830a6c1c88363015253ec14787370d7e1b1489980af008200a40ea813080eb151c15380ed0042506c0d2805305360efc1c8875902f6140c06a847680a7151c010941b034a0efc15380ed07220d8c05480751a76052402984870ee60a6401780690862039c13b827b067e542c0dc4075877e0e441b18491022e244403a40a9844e036421c80a90129038606e93c681a714a43b240538ee60d243ac92b90d22044c306817b25a20b4c16880070592089c01480dd04e2014a03ac0d301c253b403a411786921d6495c86910c1a1874003811302f64b44169834b022e089c01480dd00fa4f72089d2b90c1a001c19f93c701b203742b0410d919a4492070c39f0e6e1af417440d38c8e1b0c475409ba46a192203fcf49058e458203ac18b11d5018e4a080632aed008615380ed08760082031c5df1281014e03e80748043003401080e10136014c3798e4c80a70a9c07680210272037c04d84cb01c20c1c345810d1dbe0c4c067813700a61ba409f859b0279014e15380ed01be026c26580210272033c0708137073a0c1c189868b01a6043408980531dbe06642a3807f1e86065436b817d04be53b40c5858b094a0b0c2d6860d011e018c07c8097099a0baa031c47301ea018a047c5811c6222e46e640638296107c0318f571f9a023c04680cd0f164a5c43587c90cde195c8a8414b952e23541db8bb6826f121c213409b854e03b411482a701da00840708307073a04e406f8271013601fc1898137067a064c13d80f101ee49f41564137854e03b401080e1060e0e7409c80df04e2026c2a3819900fe1d7c34580d30626058c09b847302960b5c128813c8297146c15a82c3004a37942534137854e03b401080e1073a04e406f82710136151c0cc807f0ebe0c4c09b80f52436402c8e492270812081409e413781c20a9c076839d0272037c138809b0a8e066403f875f054e03b41ce80210d160c1c069831302c64f1c09b82d7082a04f209bc2c3004a4a8a069c51b023e052c94484a68137121c114842680ff00840708313060e0a9c0768139032a) (ReplayFast.packedGroup 6 0x11d4065846c80431d440ec40198a6651aa00bc185189100360108053033201140318053001a005c00c8c910a36133465989e10d4a321c3fb83ce80c7003400b8cc109ae148465f8683099a50d46594053808a003400b84cd00a623ec659405380a6005c66084d70ad5014e00b8b49008a005c12d8c90808b01145608017802e018c00684cd09aa044472d86650a36072ca1a8d38802f018c029850d099a126c3cb883d002e14b42a581d509361e5c3fb8017280a1e540068019090e361c7a48d250722066446580750d0e19dc1a3940d1719005e00b8d9c80c7014c26a84cd00fe0214022806315ca0d6c285800d008a0064243835d110a223c3bd940500d23d2403a8ad70d0e19dc1c88199068e50345454085808a2c3a03ac3e52a89014e029947900a6003400c83690722135c26a85671a8e021429084871e92021c331807502f1021645180a90e0a45847a481870cf600bc0b28101020604c44a483e5026d014e02980850a1a3d3c00689710d0613340694085801a133403f86831e9201a203fc0450ce5014e00b800d00fe014c2868359099a126c3cb80850fee292424c873880a7011400b8ad115b60a4cab4834f099a1fdc0298b0480ff003400c81f700fe14341ac84cd093604443cc87e1010a096c5248e0906460ac433280990142278405640a1802e24143dc85488133135c00b8f491b19021600b8915123e347a03fc045002e003426684d7160a247c58a4069808a2bfa033c0b9251d018e00b8b11008b00340108045099a135465980a119310116022800d032a018c05088e080c706540318045808a0d3c297823f015601141a7893d0fea2244297806728d61a5c8ad863706fe0064a6d80c52892184a033c045069e14bc1bf94db018a184c091823f27d6005c00c8067015a33dc1cb86bb01fd019e00b800d008a4fac05680a12a4901160ce804480a71f7c8b094451e910116033870d001a135405b804500d23402022c00d016e006405485230c96045402280531a01019e0ca8067099a349400680b7010a01fc05084d51a0101fe0068b5b199622aca8484d50d0606b2033c4cd001a006403f8d25016e02a41ba80bd1146030c34192ed008a187403383bb005a346447383e90f1901fe00684d709aa535c0508d0280eb180c91a401981b201d400c80ed00fe50143fb8797093602643fa889101c101fe03f8c4881db026403f80750032005c2668c4b18e22aec2868a49187a135c0a08c810d7652e203fc075033201fc03a8019013203b40a7889b0ef6501456b40ed8716143424d8a490f2a061427e40d9833201d2056c0171b1101fe03a8199002e01d400c809900fe070c3fb879708b102660ca8075802e003403a809903820364541849b09ae1e5c59e87f70b062cbc485947903962cfa04cc07501da2d2406c80ad071601d400b81db0772225404c8a8a81b303b403a8b49015a14b403a801701b206745af40d9869e076c8ad40ad80ea005c5c74075801a14bc03a81c1015a044c28584cd01b2126c09e88fb18bd044e0568075038214bc06c850d04b6126c26b813d1886318ca3c8c6481b3036403a8ab681b301d405681c10a5e00340ce80d90226028408b834f22b6005c4774117833a3122089c19d0382005c622834f08ba456a06cc1c127d63122056c075002e31f203ac0ed001a044c056871701b2133403a88fb194d01d605680d9022614bc266825b06c21c5c380838902be003424d811109ae1e549d39245112204a426a8db12902089c0e58cd304de01d409f40ad8226142c29780ed001a02b41b0811709361e5c3cf883d111e063a056c017015a2c4208bc0171985044e06c81170e2e03b408e811309be32ba08ec71704b6135c6bc94791a2d045e06c80171b3a005c12d8d2728f2236a06cc0d9002e087206cc0ad0e2e003406c811d1ae2028400b84d5022d047638b80ed27d632aa06cc717033a003406c811d0142135467e411d833a344a06cc19d0256061474440ad833a03b400b807f19860e242978017069e0cdca6d40a1816e121c08e4085833a01fe00b8d2680eb0c2c1c780ac80b3239c26240178042016403a808519820d54006801716920654560851b00fe321c26680a11d8501fe02c807f002e2d2406f8f7703c1005e02c800d00ea096c26684d7158232cc00b8cbe814304ec659408580fe016400680a10fa501d602c8075192101fe02c801901da2d24076800d00b201fc12d80851582133400b8cb2810b016407687d280ff016403a80ed1921016600680850a1a133424d879f111e01fc12d8a491c120c8c99381b700b22e84306823b2aba2ca40c88c0c80b301fc042850d14920df424d87970fee55a412d84cd001a016406c80a11b0e2e344f08cf481b32cec63588f518f501fe0428111099a003402c807500fe02846928e5b0cca034e28d94351a3101fe266800d00b201d403f80d91a3101fe042849b0f2a491403a807e810b021409c80d302e609740c8c00d092209020b9c17300b200340508085161d05ce069800d010a016412e80d98a8a058c38380d88273021403a8ad681b31acc4989075086e23649e440d3842a02160ca808501b21c3400680b700b2005c26680d3027201a40d340d381a6142c00680b7069e1c7caa087f70ffa135444387f30e26152c33281730c86536c62780cb1a6104e61cf85230c96)) (q (ReplayFast.packedGroup 6 0x9c0008397033a0634a0b827701d6015c10b821101d223e202bc56f00ae3d2c87282191fd5015e0b9817502ca28ac0a740518f02035400a80af0056068c013819d000203bc07580ed00ae084430694cd028601440b9824b02c903b631a8217299a114a015c1a3004e066431b8397033a0004110803f24da24ac991860d036a4fe4062802b225e045c0c280ec81ab0e5c06a833f054211ec13b410d843a080a06ac39705f1000614780010346009c0cc881306060e5c79980d50e6e04349a8934300e61d64373813c821b1cdc01386bb0eb1035614d83030332000408f85cb0d9244cc9a8400183320c0c1b18695072e0a3c00085cb04f603ac2e3810c80030d8c14d828f06060b4c32f8fdb00020e5c098834701aa09da086c29b0d923ccc10b810c823f0a6c181913306c60e5c157829b060644cc0cc839703664d4408f88e6827b10b409e42af8002175c1698fdb07ae19fc09841e988860bc443f81e8855b16f49c742aba1ee05547f240c7818e4602154c62307650a8e1b582a304ad02d61b580b503a20a8e256825281af02d406b418599aa061214fc37909ce178a14cc76d1ae10a5624894f8851b17cc28485f8850343e40aa8fe684fb2f147d88b1e84df402c2308f9884c71d8c773875e802f005c69340a38736028c31383c684c30c74481831e84bf0cac8f0425d87361a6212dd10f22160fdc88240b38df202cc37e4247868a16ca0fbcad7161a091c57f411d823a02840d18d0a8143047412d811d03ee359c050848b04ba356c29e825f1ac6098c130425f83ee359c08e80a1091609746ad84910a2a1bec0cf8d6501a62baa050c1f71ace04740cd8b6b04be067c57582631ac602846b280d310f224e46ad42638ef222a40d48d5a84bf04741c0853d1ab654b43d4889928a6358c43c8d650ea21a0cab2425b83362daa0fbc11d03ee122c12f41f7823a096c28a853f033615645b581f7033e056c575855d0fed097e08e825b0412358c26c8d2e84b7097c12d4261833e2baa12fcd5b023a145425e848b04bb1344697425b9ab609041a9825b1ca22daa12dc19b0239094629f83390442089447493fa849f0b64a1e85cd05b9092e0858a3e848f1b5c120424386a63942120c2410486009c0c8933f03e9090e0cf84d3161909060cd823b832a045a11ac02703e905ae3a8816a82ef1fd40bb83208467146440742298d165542113c65709e61a9a0b7c8210fed053609a8227165104d660681790a6a08a4552814d17de0dfc095816f014a1ef460a8135274d05360bc8757045205bc0528363062205341bc83c0829b05e4114816f014a1ef460a8311181a04ac55287570a6a05f49d3810b0dca1a2c0a4814d0dfa243c0d64229833e05e2113c19b02f105be552811102de30341048c17071a14ec11393a710323052113c123025213bc35d8be68413124429e85150e961acc17a94930da2173419d849f296e06c20b7c515154a05bc60b8727097a2f9c1c2954f09a214445fc848517fd05be0958535154a04441ac838d1272553c9d387a30a2230543cb8bff0d0605bc04b864309a22fe20eac1290642138c70e41c18ada09f20d6cfad02ae426a04dd2b30135069e60b83351acd06261258b6a82072a94a178aea80cf04ac0968b5280030d0c00082ce8057009c0ce806702060754306851300560f0c5eb81ac805708841b280b904a606dc0ce81d5004e040c1b080670c1a069c5d0888b0fc2089c3ac802b041206b40c481c0844f08841b280b904a654f4033802707220f0443a819d03aa06b4081935d034d04f604782171e9604f20ddc1f5022e061e052935d0225060e29c8182818704e4402813a817b0e6c13040a5830e02940cd8b48814b011405280c2808b061c0528c91017a2b0428a804519661db42488489194232ac29c81bb198612a464392f90f461e5ca1882068377061c0228cb30eda32ac2448ca1086a03bc05280bd15821cac1138be501a633040dd8717184906ee05e8ac11092233c0dd8cbe844f02f45608ca10a22061c29e88650bfa1e52022c1870a2a02f456080a519220dfc3c792450fea01144548cc2808b0294648837f030e1e3c3d387770a7e1564245848919323284655872f008a18dc16f8c24814b068c0c3400d801a0292013c00d004d08760069498843300349384215801a11fa0fbc00d253907d60068d9083d3003424141e1801a12020ecc00d1afd07560068a88838300345a841ad801a2d1a0d3c00d170906460068b82831f00346904187801a32e20c2c00d197905e60068c1082eb00345cc4173801a2f3a0b2c00d1529053e0068bbc827f00345e6413d801a2ec209dc00d1aed04e60068c72823b00346ae4117801a2c1a08ac00d19d9044e0068d8e820700345c340ff801a364a076c00d1b2d03860068d4081b300346a240d3871a14ec2ae88950f46211c0c186970431030e0068cb9033e00346488cb915820d4c728893d19661fd43fb853d092222042ae8cc30e8e330205ec00d033e32e205bc631094902b686090cd07f6431a055c381089d01663638058812b0254017404d894210a424a804c815316849fc40a18a321d442ac409989161752042c355047d01d63a5807500fd008628c802080ff0e7c9fd40758d565232034c8f70bf1018e196906280a7144c04f8835111a0ebca188174808b14d4402843507ba) (q (ReplayFast.packedGroup 6 0x2b9434183811a72066c5b1954f0a22028424495648187394469c40bd9a7e02f457280c31a0a036412182ca8187068c06c40bd833e0362056c4eb2ac5015602a80ac81230524466806b061a022202ac05521920fdc861405588020152034c069221e440c1fd910880ab103485f40458e4e335c3a5837d00622b9c02a8285050e35245b18bb317f21c0406d829105260114189868b12d101563a5803101222b9c572872706fa14fc1d687f70f2e4fcc10480f70292047426780548123145c24484bc80632b947b3809128ca1224018872719ae0e0c3de80bd17c2182c64a40bd8a321c9c66b86830e4a0cb49fd94930d2e34e40a68285096900c60188d0081233d9c0778c51073e4f0c25f40718a7a0002028c19b0001010639b94ed031500ae03893208033064c383839f1cc611ec991400da51a1a8a000c001022a00ac0c88129070a0064006813b046a14e42dc80508057066400c400d814a00641b18235000204540068311033206441c2819d022e0d8402087a31d921e3c07f874d03b1003606b802b03b2044c006823506c20142006c001022a20a407f8235033a045c26c80e103960474515817901221e8c0064091846a067408b851309220e541b18797110e010437189630bc21c5404884f104920e541b1953d1cde074c1df89568123183404b8001022a0e140af82350e020a446de87c7046e05e2020c2350a26221c38a87970bc2000408a838502be1c0442182910f8e08dc41081788057134c0894019846a063c0008115214e000408a87f50fee491400c800d032100663cb8001022a063c1bd8235032a045c0f18d371e8d003609892f8800300640528001031e0d3c0068191027a030a000c00d032200ac07f853b000204e41c48019033a045c11a80a50d26030a015c2350032067408b8513000204e40068191014a0354089874d298e0762006c041001a3e3c08f400d801a04e400c80a5031e0df411a882f04750036006804100320294015818f004e08d40ca80df018602f408b85b10246044c417851302d23bf41918e09264e07fc09f404181fe00640cc8195031e08d40528837022d006600c811701da06540c84019803203b40c84019846a144c0ae80e9031e1c0414d800d02c604340898ed303b2006409c80df01a205e4048838101fe229435a8041027e04ec06782890a62469c0bb907901ba46c2048c0e9031e08d40b1810d02260a6c0068ed303b2006409c80d102f2144c15382db0122046439588a50d6a010409f80cf0512469c3e28883236216fc2ca822682330a6c0068ed303b20e640c780ff0a6651ac34b92ce803303a40c7829b001a0df404881190d2e1ad400c80fe82330e6400692ce812308d444a8891012103b6074817d034a03a40c7810d022608d41aa80ed1ca20762076c00d01da03fc08c81390e2e04ea086c027001a02f2076c36d02c24d7c363818c8123210c048836b02f103a601380e881af06640c840c3846a029406b819101da0674015811726761e5492280c281db035c0c88235014a0d6c013818f021a063c1bf800d01fe1d7c3d291b3050604e206bc0a50332063c11d8235267620dc3cb80ff0fee132c0e180df027100360768143031e035c07f8235001a044c18380a5106e08ea006c14301ae009c3af823501da063c07f8195022e20dc3bc8513014a07640cb830502823ddc4f0810b01d60032076c143046a035c013875f01da064206bc0d7031e050e185811f8226035601380d481af08d41aa80d70322047c09ec1230c2604c629c813a823f035c0c88235004e04361aa83a51ca21f0c0ec40d7846a009c08681950996045c06f80e701de04e41be895b105e1834052845301ae0862086c23506aa009c1d2812305e61dc41318763014a0c3409f8195022e144c99d882f1c12044477e8799064607fc99240bd81aa063c0fa86d70ec603b40c88195022e144c08680ff095202f2086c195022e1de40cb81d9021605047bb80eb02a103b60c783551ca224f40ec87f5095203fc922816d018500360068f2a81ab03a406a80a481d306640ce8191022e00ac181829b06c607d442187a3018503560fa935d00a1031e2b293c4816f0bb4138406984b6103420091008057068c000c19d018e00040cc8235022e03fc9b78190800301a409f800100d20354185802b07a202dc8d991eb040a08047f69053229102de000802b00d203541e886bb03ae02da06ac001004e06ea063c02b0d6a1b1c08980bd89a6076205bc57b01ee0432034c309017a01a405b40bd861200ac00083910782229c197833103324d4c3c0827925be03ac07785cb042e08442d281df119a1aec21488f6816f06741848027005600040cc80bd067e4d4c3ac86bb0dc2233405b40bd804e1e0407582170dce1d62034c02b072253d42ee86c500d24f4475a873701d609e410b82110b4a0d1a034d4f506621e0405e870b01d617b4034402b8346009c01581f48183146401340af818e3d6c0f980c0805702bc015830b0002061a015c001014a068c01381990056000405780d507260e5c0fa821d0322144c99d93270f2a0a44191924505f61e3c09181d9257e23ac07f40d58346009c9a6836501ce49b43068111147e07d2057c1a300a3067408b402b872e48fc0c68051077a00aa02bc11d1736185c5e94051872e5152015c18d01aa005401580510346) (ReplayFast.packedGroup 6 0x3fc01980270e3203d402a804d006a0944130925f0631015638c87e4809b009c019871901de03fc24580311066124418c88cf0c9e136426880e518d900e600a801d011100ce2c48039009a009c2a8803301e203041b987050922091c06a8258807300e4013819b034603840cf81f71a462e2c1218d84807300cc01c869101e20134013855100aa03ac03784ed128901be017806989b200c201cc03301e20134013855100aa066c070819f06e64cb401c84a50d1a1c6412b825903ba01f42124055aa7a03041b987050046125410d404d804e00cc06085590a7a013404380311d16158a026c0270182156429e83732532189405685bb1ece00cc078819b034601dc070819f0c3620cc18f81dd04a6088432781f7023a0294288811129621e643c981590232035c06c80db235a09f4095828718d500e60408083119a00c474585f900aa054c034403381c2009c060819b009e19740378033094a252c2508231015a1c6401c8027018200cc25281a30d2208c44a5819b01c2067c07c803f019e013403980310c02029408881f6819f0304019823112960454070804f0cba01bc05880ed2a8e23ca058c1ad014f054c0aa8f9e8073009c0d180c501ce502c12b820b022500ce0608115004e0384027865d00de07c406f819b033e0dcc117870d019e03a4019930101da00c4aa38889014e125424e88f301a200e42ce8121054e06fc3d9886f09b2157a053c0c1093e1a44027802701c2197403780332602066c0cf8373014e03e408692c7022e0482053c5890182127c027865d004e03840378033022a03b42f8857701d2551c0188297033e0dcc38280a7016210f415d8505023e154494c411f8d22013c060865d004e03840378033022a03b4074954700620a5c06f819b0b12067c38c824d03460d3408e80a503ee0de423a85110532553c5b941158cf636da037c28d009d00ce01380cf01d20304027865d01c2067c1b99467006615fc2bb85f111e25284058931e8067013c08a849f0cf600cc13985c900de00c208ad407042103a6067810b0182013c32e802703363d9c2c480e106e61c1429e876d2aae124406a944709de1d5433286910cf6091c2e49363057e4f64139825504b203b41f381b701ce0adc01f88cf296e1edc1bc80a5048a005c6248d1704d62d7a06fc0c1009e197401380e9019e037c3b6955709de19ec9b182bf01da0a0206fc0e9019e013c117881505024c0400180df1fe204541fa954711650456001951b0fb5037e0aa81ff1286440a067c0cf0b12030401383730e0a14f4aab849101aa1a44123804b04b1033e013819b01c2067c1b99351119a0524039863108521a4414d80cf0e86037a074c0c1009e1974013819b1ece03840cf84a5129608c434881a301d20134a058149006245cc98580f9119e15a404b811481d303a40a981571f6504660ed812b08b9045e011801d01c5045600b829f014a0fcc4624039816200e2089c0d9035904360e48039a58e00e207fc1a3004d03b61b9820b04e6187c75d40e9a13a05547d240e1a8ca009a027c04f086200c206fc0310bf2013a06cc027033e07dc06b80db025204ac674803501b2362492288d081b7009c5be8b8b00ce030c01a8b8e81b304ac6d88d8881af2d7c0958d1881ab555c38c876c819f071c0e885f926d6033a068c0d501a23fdc201920281ab48640a591f881a30fdc1fe9008801b003437a845680f301e401840cf8856261401840bd811e00c2050c16f259901be15583ff050100c60188d01008b068c0004031808a00c405080e101b614fc3a3883300de11cc2448c51033602945b1811d1a660d3c05f81d50b32036469c406f81c2011406d874701bd011601880a11a92314405e8b63124a34ca018c0a101c201bc0188d4718a235241be8285050e0d545fc8bb3033e033c5724031808a00c407085d51a9501be022803101c23d9c6a54045814200c40708473091231446a5811d1a660a14143853f17f22ecc022874709ce14641b9803507424a6466b8b630c4a187c2cc81e500de34e46a3883325b20292022c0e1033e2b941a980a118a20df46a480451a8e033e06b80d1038e291466b404581c200c46a5819f0142314406780e102fa0112050c0e1033e34cc57280d501d2027c07080a109120472074c0e10142122457280e90a220472074cae501aa54d43cd881b01c2028424480e908e6036c1cf853f1a9204743a3843508921d0439f860d0b96191437f40e9814211cc07080d50a26122408e8d330c2e219404f942481b31b1c66b40a181c2067c57280db01b203541a880e90e8e0282074c0e101bf1f4406d40a19a924cfc050893c81bb1e5c3fb952881b700c46a540d9817a2d8a06bcd490956326206ac0311a9603840cf839f01c214fc05e8ae506a603543a384e7038a1d0439f8b2517ee2f842e5864506fe14e437f823f09ee335c11e8bf481ab03543fb80bd16c654a457240d595ca0d4c05e80e101aa2fec5b28019193634d429c823f27d6335c30983711a7903563cb8bf900324cec64c40d1860a0d9a050c0a10fed00c6070848f01c200c46a380c31a7214f445487f509222204067c19b16c5030e3bc82408063030c6a4803101c1030e1aa80bd16c6030c05e8b6301c2067c0698ae4817b066c07040a19a7215746a44031874a1ef40528d010ea2526c0188819017a)))) (q (q (ReplayFast.packedGroup 6 0x1a406d8c790d6e31aa02bc1c5026617242e381b7034a03dc077820300ae179403480db03be361202bc27b0422036c03c8057179501e606d827b00f208a47ca846f1fb908a602b845c8423036c0ef8c6a826707140b482110bea04cc0db81a501ee036402b9546842303dc0e28169036e06940cb81b3045208bc11880b1288e4af41088295003908c60e2917301b108be0e281b704521bc40ee4229aa8e03620c7c1b701ee0362096c12d02522a1a0bfc051119a063a0b7c22902fe06dc0b786f301f505be114816f02fd08a611481b7009e01ec9e242298b9249a40ee954682ff06dc06a416f80f605a20a0c17f02dd03560a080b301a905060a080d100de47da0a0c14123f906068ec80ed23c905060679214810348048ff91fd01aa508404092050ca21b740c040d581aa03b48fa413982720504a8d41678346059c9354227892208620b6c16d00de037c7f140fb844e034407d4227a3b2033c8ef42218442034403791b4844346f406791b6843b07cc8c24179888e0472000c1790001086e3a78000826304c4000416182c2000209ac1350001047e08f800084334504000421784520002109c26d000102b6056800084174fcc000408f811e0002104c2510001026604c800081a7034c00040218042000203fc07f0001081616e8000840725d400042018aba00020fdc4bd000107d6277800083d31db400041e18e4e00020efc6d100010776aab800083b33d9c00041d7aaca00020ead3810001074628a8000839f14fc00041c98e8e00020e2c48b0001070e2448000837f121400041bd8e9600020ddc559000106de2ab8000836b155400041b38aa600020d6c551000106962a780008347145c00040fb80de475a05fc0010aae02fa03dc0fb00f5067e9f3827a833b000428b85c505fe48d4326409b8002145c2e2809a8337000428a88ac83333cec0004197833e00020abc1571e4e3ed20abc15702aa427a0cad0c302a644120c9c06d264106463f38000831f1bcc05841698bf205a42f8418d81e228da0c3d1170de643ea057c0af0de613946a6418585ee013a0bdc003016601bc8a7414181be01bc7dd81f31f8d04fe0bd8140817f04fc05f8031241d05fe06f80d100de3fba0bdc0df00de3fda0bcc4850a2e156407884f5254105de110887304ed05d60ba806f01da47020bad1b7016646e20b9c5f902d24c2a0b8c92d03f645320b6d1d900623f9a0a0c16d240502068c692010102422206cc14101b200c48fd401f8b82007a0b7c16f1fe203648fa416f8062033c7fe416d806240220b5c0691a4505a62f685a30bd6000406d80692aae3612013c691004d0596068806f1fde3e848b981531f5d04c644388350261058e287851315a505863a893b682bb05747fa80ed2019057601880bf2411056608e8d7b0c2e301a0a8cbef02f604720a7c35306a22a920a6c39b1e19044e02790a10225016e35d805a829737b4a944143865a4f0a0a0cffb019e400a09fd01101da3fea09ed08f01da422209dd04301da413209cc1391fb201bc7eb413981be00c48db40fb804603ea09ac0ad1bb5007e00f82e510f504c62ae8aa482430b04257825e804b0a6c1b5953d0442064c8388397004a094a08fcbad10be4a6a08cc36106be2a9208bc3392732018a08ac47b0629044e4aa80b300de463c8dc81f3229d04461fa81e0821b0fd41ea40ff87ea0f7a018c413006103b6208803081d311d401840e1881e00c206fc4190061036e268803081b3101c01840d5880a00c2068c3ff0061033e1fc8030817f107401840b3882e00c202cc54100b1024e29c8092813f10340f4408f80ea093a042c51d0229020602f82ac804f08cc013407d8f7a009a03bc5130dc5007600e81bc801b2df403a8aff19d2003468c407584120002037c40b0061015e9ba8491127d0036000853f0e9604a41c282db02fa01dc037949500fe01d40a486970266003405287bd003204d49f980f5091204742b78861013e015c80d400d82520e14006406f80ee0d4c000853f0e9602040428ba500de4fcc011807d17a64cec0524085800214fc3a5808527e6122c104803109a231aa042c077000214fc3a5806f050e07549f9807d01490206094838502fa1e543cb92450fee4be40bf853904fa0ea4630407d80021d2c128836b0e961a2c24580f5016653a41294077800214fc3a5807d27e611cc24480f50412047404080a50f7a0c4c345893500ed020628880010a7e04a41c284572a9e1a5c63585991ae101f6000874b02520e1403f80750d2e04cc03e80a5001b003426e841a80fb0c4c0e7821280ef01bc63d80850a723182037c00100de0a14104814c80df0d4c0ea939d017e02943fa87f7248a1e5c97c880509ba05c40858001045235c202ac6ad116101362d28e2e8067171c4ea4023806603dc01140358de203ca011c0270066122c018819f004600d42ab88330b360fb47d4801d002204840584035804e14f401180330916122406083730e0a05ac24894c1048e01544a580350d824eb4ab74035806213042fd808e8047009c01980c106e6209401380330a9e00d43488027006612240cf80c10e0a1284026860d0c3e001c282843d0026008c090404d8182009c0198373009901560138033091203041b987050c4a16ac94c82550a9a091a01ac033004e03041b98035009b155c94c403589fe) (q (ReplayFast.packedGroup 6 0x7e4503843909ea13ec0df81f1009e084c6fa83cd077e1d6c18e808300b1010e2e48a07146e10dc45b93708083006c02080f1037e013a020c01b0b9200bc0f880410be6417405740418b46168410d402f83e2006c0268043037e01242b683e505160104306885f07a6281c27d8439009e5044017938300a20a74084887505de0522020c1bf008101260f8801b037e0124026802d0b5201060208a368093068c024404d837e068c2e485a5005a012621b923510be4bf2021c01b037e07c40268f4b0092010c837944f09f60b32026c2e7009d010e0df811e808303c4027403f841e0c7a01cc00b039e06f4105402b88520502010c455008600dc7e0401f8ae24a7a00ac2fd0081004e2d0818c8023004401093cf02c100460cb8021003e00440288188802300849e7801f003602642f7805100561bb40da80390022020c07884a5093e13ec082806f0c9d00463798051003617bc0058feb21ca41b40268013002a004413a817f01620514071839700b500e65408b21163a28ac58c402b801600e48f6401f8036026402280210c6e00ac0cb801f034e01a4081401f807e14ec00f403f9b3a053c033924f0e2900ae31b81511a4a065c08c81af02c649ca010c5c5004202a400d85ef03a200ac01f80831126066c732403f8036002c2e28021015200ac21481d1003602642f7800b0b8a224c24f8219030a06c49ff87b5044a011c05b864e8057006c02885c5004202a404c85e9001613ec0568491092a124c37386f3005a089403f802b01ce00fc04080730502193c3f7805f030e047422090f4810313ec005849500fe10a2015c00b01f200ac214407f81e203ac04a406f822a00ba034c53b0ca9019e289850f15e1017e0338ce902522df2023c071037500d628883532a52394433087f71b0e221c762401f829e456a00bc197008a1d6c0ed801708ba008c00f4031825a2b22014c0451a4a054451f401f829e394200dc01b008e00d400f401b803e006c005806f01be00a40a091571f2100a6068806f003e006c075905d210d007e00d800b009e007c03780b301d6422a00fc00b009e006c075813c803700c40058029009e011c03780df02ca036c005804f028217240b486d700363ebc0b693010dd61bc409c8ff9027e195c00f40478016013c0a085c902d2006c14086f300731bc40eb401b8b92006c1f840298016023c014806900fe020401c80cf008e017c0014039801643040a991d922060144107803901e5020682e806880ff002c82e822080bf0834024905d26d6431c0a99108808f023c034803104ca033c02f800b03e603c403f85af0b9207ac023904880ff023c014806900fe01440a9800b02d2417407d9109041e00e63798039012101fe005905d218d01a6014808f001603540ba807f00da054c0c090a10006020407680690c82443a040c031001647f449680f10f760b8c09d40698016023c06a806d030242840018031022605d4132805f01da48942e080f103d604ec023c7bb25865052014c08f00d200c4062800b008e00d406a817500da02240f880bd0c820404014808b010203b491285c110ce05f49a193c5018e45ac03881a52446065c4ae8631039a4b4a040c0470016035403681010052022c04481f10062031479291fd0b6e219c0be9343278a45ac03884b90102059c03d40bd8016023c01a80d500da05d401880bd23fa24b40c087bb01e24284961813b1ce6000a05ec0470016023c01a80d500da02240f8803102ea0994076910f030203c4850813b0006023401e812f2829023e0478035a0ba002c07d803501e61bcc0eb408f811e011c059806f0062002c06a806d011207c40789045011a079c8b5920a811f02cc03780310016023c06a8175032a01b432091db241a03c408990a10b8241140bd82390076447c074870e811f00c4062800b011e17242e285c7044209ec1328210811f002c252821924d202b2018c00b006202f403780b301a2463c047918a817b002c018918d01da033c8ca9193011f172400d8e868063023c8c680311f95023e03780df1f8d01fe86080ed219901e603c8125024e099a03cc1ab0e5a1c843df878b03de04a4066406b8f1249d4399403980e2050401c80ad026a1304035814505e603ea031c14f0755015e15284970289006e0f4926903b9002e0e2818f001601e402b863701ea070c0e2847307b60d5c86c937d22d601c400d81b700a2065c0d98857017a193c047817302ba164c03f953d00c612dc39f40bd80ae070c0e2916b0036215c0d9819700a206dc86c807126fa4fd41ed800b00f218dc02280f508e6050c546926d00fe001c25b890c80ff04740818159031210d429c846b103e1e5c103810b044d002e02b81c3038a05bc03d93b125660e7c03f80bf279e15bc060800b066202f49fa8276817f07140e1805700f64ec4959839f004602a40bb80bc80f303dc0db81c500f203640228d170386047421a80570c6e11cc0288b5f037231240cb8ad701de14e407a81c507b61734047846b02864acc40f926d0f2e21945f74079808a07140b5405780f2015c05f80bd838a02f205fc1c5278a02fa05ec0f7017901e603c81b701de039203cc0ef04f601e42e78132834b15dc2b68dd104ba4aba099c0451892070c08e81c500d2036c63c8c6b040a077463e868b0702029427b8197156d01e613d8057038a) (ReplayFast.packedGroup 6 0x71c0228011043e0c746ce8cf517a6006426d8c7a8023001c000800506fe047427b80a5001e219400487f70fea4914a9680130cf2025c103810b00460a8c0e9953d016a221c28883530016004401280171b1236145e58d87006a31ac0e7839b1e1a3adc143934a802f008c022800b002e1d6c0f4401785360dac022839b120639bc11188e70145004e000811d032e303460b8131004e3052008c0050036002c043830501f203140538016801f03740024007800e00140388572801354a40024007800a0dfc1a992eb0e5600149228891058a0022002c19700a22a2c0038023000a0144000800f11521fdc3cb811d10ca2ca2007c00b000e07640288b8e800f01440038005000204745c68b8f145620dc59480a5001e00bc58f87af015618342228097002241c459d401186d6014400588d3050e1fdc0508201017637ac02f90ec801f01445c7800503a20114005875b1716011c0618b7c800f00141a9805103a20004022800b039e07ec08e8b8d171628ac9ae8b29014a00641158b3b0756078c34d895b0fee199404b860d088a258c10f8ea703a6003c58f8287238d0016028804516bd000600280450002349400381cb0035001e0028045032e2b5a002c007003a18340d1819700a2006c0058a8b00022c3c1aa801103f607b45888a972526001408d88a08023065c5878051151601140fb81dd0cca1c440ad4007800200440e7870706a60074306800700a2002c1da8b8d06fe3944a948d870fea077483a92451af6169c302818303ca048c0fa401180220d4c00583b5002639446c34011803e03c4008401f803600b4022875b03da007c002801b03962f4a00fc01b005a01c40228051001615c4015804f07ce1d6c01980550dda015a008c01b005a0074022800b010e1d6c50384fb0022109c1f281f88003007400d800b010a0aa4284800101e21c643214013803a068c005801308a203c402785a10061004e00d801d00a2002c2d38031010e2c8400280130cee007c6fa403180360074306805100160644284804f123203e404b80b916564a1c44b819f167d00860cb8af4803b002c00d8a3701e2013c28481d51bca068c91a819704364a9c37692d704e619fc32f804b003a07d4a5040138af2001403d40118b42108c0198198801f002c0fd814c80134914448800f286624e463e400386a6004a000c00b015a014401b801b00120004005842301e2000c08e80110061000e005801b0012108c09a830f000635c2004c00b00a2002401080ad043100de01082188063486c825844323f500860f493428023006c0108065095e000c088932b01fd000e09a80510022000c5be4011808a04d4010805101ad000e0108155006214e40a98125025204d40cb801b0006021c80580f92006031422f81d1225e052c0dd81cf1609000e0188135032e0114008900b23d2472482790cf243603ac84980c9019611a401b82c3000600ec8cc81f301f900de3d8831f062e1cc40f08d88806303c4073826f200500461bf8539026a065c028801b008a00dc01887b107561fd49228c97018a118423280f923c6487c0048001002200fa01bc37f0a720d441d587f5248a325c062846104fe03e48f1904b219608e4004930122bd00c60108031006e3032018c021006200f46228bed0e2e54f468f8209120500f629c803d15662a4c14381a0807b1c7c1a98a8f18d500c666580310b6a2b8c619403786d6008c0128ccb00621ca467540098012109c00d40098036108421180f101d60024827904720a240f480a88532069002600d8421084600840758009244e483c8e69095007a110c046919d00ba06ac13280790ab6043403588028013006c2108423010e03c4010804102a6065c02880eb008a00dc021809f0011010e90391c9212648b48cc805d05a9002600d8021240e46ec846921100ba0234232826916e6044457a8a2f042a0494413809d001100de0368423084200dc021809f009205e491540498b9a4a941a08075125d010e8dd908d218a012436b804280934efc90986df008705c48c84041a3d641048f4809f23b90086010800b222500860109106806f00b40278193084d0086010801b01e2407401b8423013e445201bc02101e24074075905b00c24432010d0f31f6a00dc0708473009e055c45a930121be118c2cf81ff203a039c82d851f0efe4a5c010402f8036021c2f7800b009d00b60388212802f24f41bf8e54800b006c002802f03210016028800b003600bc002842680270d8469240058036010400981f1001603c422992fd034613d40dd8437116e067400283bf00b24ed4228400583e2004c00581a301e24bf427a81bb006610dc45b80410086114c9898005005a13ec0ce802f008a048400b80230eb63c2c1968339022e0b3412940178c5a072438c80171b0a47bc36d91f0800b07c421b850109ea002c0ce8149028e03ac083825d008a005c3ad8629121e08b40248005043a46b2024cddf05de13240e0404383e2002c01780430036004c03881a3037600cc07893c925f9010e00d802f026d010600d802f0016109c0058043008203ac13d40438b425582020c18b013500be0f8801b0082010c01780490b9a0f340f88a0709ea10dc2b68213037e0efc02c8a3709f6068c026871908a101660de825d063901363ad86ef05c1012600d8041146e07c4021802f0552))) (q (ReplayFast.packedGroup 4 0x65c0228ad706fe001c05280391622002403881a92a8100260cb8003008a2b5c00380a5069e002400240078006065c0228ad7000a01f45878355000e00267288afe800f00040018197008a2b5c03e8b0f000a04740af8075000e2c44246853b02b61b2c01040078006065c0228ad700fa2c3c002807100ea161c5884003800a057c0008045000e000c09585350012047468b8d270a2210d4381838d1272553c3d187a9014a1e5c3f5889910ca12345f780231a4a514c9d38d23021607443ec400980020014001812b000e0114005811d1a2e07440fd81d91a4634949ae8a2b014a2fbc00c8c49100a024c3d1848d00ed000e0228009001a002c0038d1903b2000c69280751a46345c00281d1092201dc029935d0f462fbc052880500323122004c00d039e001c0028001008a002c6838d090a7201d40ec8d0d1a4a4d74646800904021e8c40292f91882332400c89470052042c00a400d801a06b400380050002011408e8d171a32349c28884350bfa1e544328bef0046034c692400d800e011400581e91a310026005820a800f001c000811d000a0dfc022819700a213dc052800f040e042c00487f5248a54b400882171b1207840064011800200141bf811d09ee0294003800f10ca00243fb87f5248a54b40098679012e081c08580230546) (q (ReplayFast.packedGroup 1 0x56c08787f50fee02949228131003207f455b4009800e000c0cb804503ee2c440388ad7000a0dfc00581e909221d6c44080230fea018a003c0050006) (ReplayFast.packedGroup 0 0x18005000201140cb800b15ae04740038b0d03ee00240ec8b0f0a1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37286 : (runProg 6 (evenMask 217) (s37286,get4 s37286 0) p37286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h44 h56 h64 h72 h76 h80 h83 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,Z6853,(R u1 Z3 1)⟩,⟨Z1002,(R Z4592 u103 103),(R Z7744 u98 98),Z1002⟩,⟨Z1824,Z5478,Z1824,Z1824⟩,⟨(R u49 Z2694 49),Z6066,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3866,(R (R Z7117 u64 64) u88 88),(R u72 Z179 72)⟩,⟨(R Z1200 u83 83),Z5057,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5585,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2983,(R Z6360 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z434 65),Z4243,(R Z7353 u98 98),(R u65 Z434 65)⟩,⟨(R Z1412 u83 83),Z5180,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2325 109),(R (R Z5713 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6498 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z746 u16 16),Z4426,(R (R (R Z7577 u64 64) u83 83) u88 88),(R Z746 u16 16)⟩,⟨(R u29 Z1557 29),Z5301,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z5854,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3353,(R Z6700 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3684,(R Z6947 u88 88),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),Z4618,Z7803,(R u93 Z1070 93)⟩,⟨Z1851,Z5515,Z1851,Z1851⟩,⟨Z2770,(R Z6126 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R Z269 u8 8),Z4122,(R Z7202 u83 83),(R Z269 u8 8)⟩,⟨(R u93 Z1292 93),(R Z5094 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z5621 u56 56) u120 120),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3012,(R Z6397 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4298 u56 56) u120 120),(R Z7493 u83 83),(R Z506 u76 76)⟩,⟨(R u29 Z1468 29),Z5206,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),(R (R Z5743 u56 56) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3205,(R Z6536 u98 98),Z3205,Z3205⟩⟩,⟨⟨(R u80 Z819 80),Z4470,(R Z7630 u83 83),(R u80 Z819 80)⟩,⟨(R u93 Z1595 93),(R Z5332 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),Z5875,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,(R Z6754 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R (R Z6991 u28 28) u64 64),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z4678 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1936,Z5533,Z1936,Z1936⟩,⟨(R Z2809 u56 56),(R Z6187 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z293,Z4170,(R Z7249 u98 98),Z293⟩,⟨Z1346,(R (R Z5123 u56 56) u120 120),Z1346,Z1346⟩,⟨(R Z2236 u108 108),(R (R Z5648 u56 56) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3041,(R Z6432 u83 83),Z3041,Z3041⟩⟩,⟨⟨Z557,Z4347,(R Z7514 u28 28),Z557⟩,⟨(R u93 Z1494 93),Z5234,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),(R (R Z5779 u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3261,Z6572,Z3261,Z3261⟩⟩,⟨⟨Z906,Z4534,(R Z7661 u88 88),Z906⟩,⟨(R Z1654 u88 88),Z5389,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2590 49),(R Z5982 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,(R Z6805 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,(R Z7084 u28 28),(R u1 Z101 1)⟩,⟨Z1149,(R (R Z4711 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1984,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1984,Z1984⟩,⟨(R u113 Z2933 113),(R Z6252 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z343,Z4206,(R (R Z7320 u83 83) u88 88),Z343⟩,⟨Z1376,Z5151,Z1376,Z1376⟩,⟨(R u45 Z2300 45),(R Z5682 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3079,(R Z6464 u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4384,Z7540,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),Z5265,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2493 49),Z5810,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3315 u120 120),Z6654,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z941,(R Z4560 u103 103),(R Z7703 u28 28),Z941⟩,⟨Z1788,Z5433,Z1788,Z1788⟩,⟨(R Z2654 u56 56),Z6020,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3566,(R (R Z6828 u64 64) u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3637,Z6860,(R u1 Z11 1)⟩,⟨Z1029,Z4602,(R Z7754 u98 98),Z1029⟩,⟨Z1828,(R Z5485 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2726 113),Z6082,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3875,(R Z7129 u98 98),(R Z191 u76 76)⟩,⟨Z1212,Z5068,Z1212,Z1212⟩,⟨(R u72 Z2071 72),Z5595,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2987,Z6366,Z2987,Z2987⟩⟩,⟨⟨Z455,Z4252,Z7362,Z455⟩,⟨Z1444,Z5184,Z1444,Z1444⟩,⟨(R u45 Z2331 45),Z5719,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6512 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),Z4435,(R (R (R Z7587 u28 28) u64 64) u83 83),(R u80 Z755 80)⟩,⟨(R u29 Z1567 29),Z5306,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R (R Z5859 u56 56) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3382,(R Z6719 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,Z6951,(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R Z4627 u103 103),Z7808,(R u93 Z1083 93)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5519,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2780,Z6134,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z277 72),Z4136,Z7207,(R u72 Z277 72)⟩,⟨Z1316,Z5100,Z1316,Z1316⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z5627 u103 103),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3023,(R (R Z6404 u83 83) u88 88),Z3023,Z3023⟩⟩,⟨⟨(R u12 Z518 12),Z4313,(R (R Z7500 u64 64) u83 83),(R u12 Z518 12)⟩,⟨(R u29 Z1477 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),Z5750,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,(R Z6548 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4498 u56 56) u120 120),(R (R Z7637 u28 28) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5348 u56 56) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2555 113),Z5939,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3465,(R Z6766 u83 83),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,Z7001,(R u65 Z64 65)⟩,⟨Z1127,Z4684,Z1127,Z1127⟩,⟨Z1948,(R (R Z5538 u56 56) u120 120),Z1948,Z1948⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6192 u28 28),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z315,Z4178,Z7259,Z315⟩,⟨Z1350,Z5132,Z1350,Z1350⟩,⟨(R Z2240 u108 108),Z5654,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3045,(R Z6442 u83 83),Z3045,Z3045⟩⟩,⟨⟨(R Z561 u76 76),Z4358,(R (R Z7521 u28 28) u64 64),(R Z561 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u44 Z2440 44),(R (R Z5784 u56 56) u120 120),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3294,Z6586,Z3294,Z3294⟩⟩,⟨⟨Z921,Z4542,(R (R Z7666 u64 64) u88 88),Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5403,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R Z5990 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3524,(R Z6809 u83 83),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,Z7089,(R u65 Z115 65)⟩,⟨Z1158,(R (R Z4716 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1996,Z5572,Z1996,Z1996⟩,⟨Z2964,Z6262,Z2964,Z2964⟩⟩,⟨⟨(R u72 Z383 72),Z4215,(R (R Z7331 u64 64) u83 83),(R u72 Z383 72)⟩,⟨(R Z1382 u28 28),(R Z5157 u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2313 109),(R (R Z5694 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3085,(R Z6476 u88 88),Z3085,Z3085⟩⟩,⟨⟨Z671,(R Z4392 u103 103),Z7544,Z671⟩,⟨(R u93 Z1530 93),Z5280,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2502 49),Z5814,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3319,Z6662,Z3319,Z3319⟩⟩,⟨⟨Z958,Z4572,(R (R Z7711 u28 28) u64 64),Z958⟩,⟨Z1811,Z5451,Z1811,Z1811⟩,⟨Z2668,(R Z6028 u64 64),Z2668,Z2668⟩,⟨Z3589,(R Z6833 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z6873 u64 64),(R u65 Z19 65)⟩,⟨(R (R Z1036 u83 83) u88 88),(R (R Z4607 u56 56) u120 120),(R (R Z7765 u64 64) u98 98),(R (R Z1036 u83 83) u88 88)⟩,⟨(R u44 Z1832 44),(R (R Z5499 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2743,Z6090,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z233 65),Z3880,Z7150,(R u65 Z233 65)⟩,⟨Z1254,(R Z5080 u103 103),Z1254,Z1254⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5604 u56 56) u120 120),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2991 106),Z6380,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u12 Z471 12),Z4262,Z7373,(R u12 Z471 12)⟩,⟨Z1452,(R (R Z5189 u56 56) u120 120),Z1452,Z1452⟩,⟨(R u45 Z2338 45),Z5724,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3180 u64 64),(R Z6522 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z760 80),Z4450,(R (R (R Z7596 u64 64) u83 83) u98 98),(R u80 Z760 80)⟩,⟨(R u93 Z1581 93),Z5310,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R (R Z5864 u56 56) u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3433,(R Z6738 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R (R Z6959 u83 83) u88 88),(R u1 Z36 1)⟩,⟨Z1096,(R (R (R Z4634 u56 56) u103 103) u120 120),Z1096,Z1096⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5524 u103 103),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2784 u120 120),Z6148,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4143,(R Z7232 u88 88),(R u72 Z285 72)⟩,⟨(R Z1330 u28 28),(R Z5107 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 Z2199 44),Z5638,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3030,(R (R Z6412 u83 83) u98 98),Z3030,Z3030⟩⟩,⟨⟨Z525,Z4322,(R Z7504 u88 88),Z525⟩,⟨(R u93 Z1486 93),Z5225,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2393 45),(R Z5762 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3234 u64 64),(R Z6556 u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4510,(R (R Z7641 u28 28) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5377,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2576 49),Z5954,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,Z6770,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3794,(R Z7026 u64 64),(R Z87 u98 98)⟩,⟨Z1140,Z4691,Z1140,Z1140⟩,⟨(R Z1972 u98 98),(R (R Z5547 u56 56) u120 120),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6210,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z323 u8 8),Z4186,(R Z7307 u83 83),(R Z323 u8 8)⟩,⟨Z1355,Z5137,Z1355,Z1355⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5660,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3049,(R (R Z6448 u64 64) u83 83),Z3049,Z3049⟩⟩,⟨⟨(R u12 Z567 12),Z4367,(R Z7529 u98 98),(R u12 Z567 12)⟩,⟨(R u29 Z1502 29),Z5253,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2471 80),(R Z5791 u103 103),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3302,(R Z6600 u64 64),Z3302,Z3302⟩⟩,⟨⟨Z926,Z4550,(R Z7685 u88 88),Z926⟩,⟨(R Z1733 u42 42),Z5411,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2626 u83 83),Z5998,(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3540,(R Z6815 u83 83),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R Z7094 u64 64),(R u65 Z127 65)⟩,⟨Z1165,Z4722,Z1165,Z1165⟩,⟨Z2003,Z5576,Z2003,Z2003⟩,⟨(R Z2971 u42 42),Z6286,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4223 u103 103),(R Z7341 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1393,Z5164,Z1393,Z1393⟩,⟨(R u109 Z2317 109),Z5701,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3093,(R Z6484 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4406 u56 56) u120 120),(R Z7556 u64 64),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5286 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3326,(R Z6672 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z989,Z4578,(R Z7728 u28 28),Z989⟩,⟨Z1815,Z5462,Z1815,Z1815⟩,⟨(R Z2675 u120 120),Z6046,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3596,(R Z6840 u98 98),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R Z6921 u28 28),(R u65 Z23 65)⟩,⟨Z1042,Z4612,Z7773,Z1042⟩,⟨(R u44 Z1836 44),Z5507,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2755 u56 56),Z6114,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z255,Z3885,(R Z7176 u88 88),Z255⟩,⟨Z1278,Z5086,Z1278,Z1278⟩,⟨(R u109 Z2122 109),(R (R Z5613 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3003,Z6388,Z3003,Z3003⟩⟩,⟨⟨Z502,Z4278,(R (R Z7489 u83 83) u88 88),Z502⟩,⟨(R Z1462 u76 76),Z5193,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2358 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3195,(R Z6528 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4462,(R (R Z7611 u64 64) u83 83),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1591 93),Z5322,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R (R Z5869 u56 56) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3454,(R Z6747 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z6974 u88 88),(R u1 Z40 1)⟩,⟨Z1107,(R Z4642 u103 103),Z1107,Z1107⟩,⟨(R u109 Z1906 109),Z5529,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2801,Z6178,Z2801,Z2801⟩⟩,⟨⟨(R u72 Z289 72),Z4154,(R Z7239 u28 28),(R u72 Z289 72)⟩,⟨Z1341,Z5113,Z1341,Z1341⟩,⟨Z2230,(R (R Z5643 u56 56) u120 120),Z2230,Z2230⟩,⟨Z3034,(R Z6420 u83 83),Z3034,Z3034⟩⟩,⟨⟨Z551,Z4336,(R Z7510 u88 88),Z551⟩,⟨(R u93 Z1490 93),Z5230,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2397 45),(R (R Z5775 u56 56) u120 120),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3246,(R Z6564 u98 98),Z3246,Z3246⟩⟩,⟨⟨Z894,Z4519,(R (R Z7646 u88 88) u98 98),Z894⟩,⟨(R u80 Z1644 80),Z5381,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2586 49),Z5974,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3498,(R Z6795 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R Z7057 u28 28),(R u1 Z91 1)⟩,⟨(R Z1145 u88 88),Z4698,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1976 u98 98),Z5556,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u49 Z2901 49),(R Z6242 u83 83),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u72 Z329 72),Z4196,Z7312,(R u72 Z329 72)⟩,⟨Z1359,Z5145,Z1359,Z1359⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5675,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3054,(R (R Z6456 u88 88) u98 98),Z3054,Z3054⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4378,Z7535,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1506 29),(R Z5260 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2482 u108 108),(R Z5795 u103 103),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3311 u120 120),Z6612,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z931,Z4556,(R (R Z7689 u28 28) u98 98),Z931⟩,⟨(R Z1737 u42 42),(R Z5423 u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2650 u56 56),Z6010,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3547,(R Z6821 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3855,(R (R Z7107 u28 28) u88 88),(R u12 Z161 12)⟩,⟨(R (R Z1196 u83 83) u88 88),Z4727,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2035,(R (R Z5581 u56 56) u120 120),Z2035,Z2035⟩,⟨Z2976,(R Z6352 u83 83),Z2976,Z2976⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4238 u56 56) u120 120),(R Z7345 u28 28),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1408 u83 83),(R Z5170 u103 103),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2321 109),Z5705,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3101 u108 108),(R (R Z6490 u64 64) u88 88),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z709 80),Z4414,(R (R Z7570 u83 83) u88 88),(R u80 Z709 80)⟩,⟨Z1553,(R Z5291 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,(R Z6688 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z995,Z4586,(R Z7738 u98 98),Z995⟩,⟨(R u44 Z1820 44),(R (R Z5469 u56 56) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2679 u120 120),(R Z6056 u88 88),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3616,(R Z6846 u98 98),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R Z6855 u64 64),(R u1 Z4 1)⟩,⟨Z1005,Z4598,(R Z7745 u98 98),Z1005⟩,⟨Z1825,Z5479,Z1825,Z1825⟩,⟨(R u113 Z2708 113),Z6070,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3868,(R Z7124 u28 28),(R u72 Z180 72)⟩,⟨Z1202,Z5059,Z1202,Z1202⟩,⟨(R (R Z2056 u8 8) u56 56),Z5586,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u106 Z2984 106),(R Z6362 u98 98),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4246,(R Z7354 u98 98),(R u65 Z440 65)⟩,⟨Z1440,Z5181,Z1440,Z1440⟩,⟨(R u109 Z2326 109),Z5714,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6500 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4430,(R (R Z7582 u28 28) u83 83),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z5856,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,(R Z6706 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R Z6948 u28 28),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z4619,Z7804,(R u93 Z1076 93)⟩,⟨Z1854,Z5516,Z1854,Z1854⟩,⟨Z2777,(R Z6128 u28 28),Z2777,Z2777⟩⟩,⟨⟨(R Z270 u8 8),Z4126,(R Z7203 u88 88),(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),Z5096,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5623,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3018,(R Z6398 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z512,Z4302,(R Z7495 u83 83),Z512⟩,⟨(R u29 Z1473 29),Z5208,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2364 109),(R (R Z5747 u56 56) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3206,(R Z6538 u98 98),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4490,(R (R Z7631 u64 64) u83 83),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1604,Z5335,Z1604,Z1604⟩,⟨(R u113 Z2550 113),(R Z5906 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,Z6755,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z6993 u98 98),(R u1 Z45 1)⟩,⟨Z1117,(R (R Z4679 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1937,(R Z5534 u103 103),Z1937,Z1937⟩,⟨(R Z2810 u56 56),(R Z6188 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z298,(R (R Z4174 u56 56) u120 120),(R Z7251 u98 98),Z298⟩,⟨Z1347,Z5124,Z1347,Z1347⟩,⟨(R Z2237 u108 108),(R (R Z5649 u56 56) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3042,(R Z6434 u83 83),Z3042,Z3042⟩⟩,⟨⟨Z558,Z4350,(R Z7516 u28 28),Z558⟩,⟨(R u93 Z1495 93),Z5238,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z5780,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3263,Z6578,Z3263,Z3263⟩⟩,⟨⟨Z907,(R (R Z4538 u56 56) u120 120),(R Z7662 u88 88),Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5391 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R Z5984 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3512,(R (R Z6806 u83 83) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R Z7085 u98 98),(R u1 Z102 1)⟩,⟨Z1151,(R (R Z4712 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1986,(R Z5563 u103 103),Z1986,Z1986⟩,⟨Z2942,(R Z6254 u98 98),Z2942,Z2942⟩⟩,⟨⟨(R Z352 u103 103),Z4210,(R (R Z7321 u28 28) u83 83),(R Z352 u103 103)⟩,⟨Z1378,Z5152,Z1378,Z1378⟩,⟨(R u45 Z2304 45),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3080,(R Z6470 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4386,Z7541,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2494 49),(R (R Z5811 u56 56) u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3316 u120 120),Z6656,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z953,Z4565,(R (R Z7704 u28 28) u64 64),Z953⟩,⟨Z1789,Z5434,Z1789,Z1789⟩,⟨Z2662,Z6022,Z2662,Z2662⟩,⟨Z3572,(R (R Z6829 u28 28) u98 98),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z6862 u64 64),(R u1 Z12 1)⟩,⟨Z1030,Z4604,(R Z7755 u98 98),Z1030⟩,⟨(R u44 Z1829 44),(R Z5487 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2731,Z6084,Z2731,Z2731⟩⟩,⟨⟨Z194,Z3876,(R Z7131 u98 98),Z194⟩,⟨(R Z1222 u8 8),(R (R Z5069 u56 56) u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u72 Z2074 72),Z5597,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u106 Z2988 106),Z6367,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z459,Z4254,Z7364,Z459⟩,⟨Z1446,Z5186,Z1446,Z1446⟩,⟨(R u45 Z2332 45),(R (R Z5721 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6514 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z756 80),Z4436,(R (R Z7588 u83 83) u98 98),(R u80 Z756 80)⟩,⟨(R u29 Z1568 29),(R (R Z5307 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z5860,Z2522,Z2522⟩,⟨Z3384,Z6725,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,Z6953,(R u65 Z32 65)⟩,⟨(R u93 Z1088 93),(R Z4628 u103 103),(R Z7811 u64 64),(R u93 Z1088 93)⟩,⟨(R Z1867 u98 98),Z5520,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2781 u120 120),Z6138,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z282,Z4138,(R (R Z7215 u83 83) u88 88),Z282⟩,⟨Z1327,Z5102,Z1327,Z1327⟩,⟨Z2189,(R (R (R Z5628 u56 56) u103 103) u120 120),Z2189,Z2189⟩,⟨Z3026,(R (R Z6406 u28 28) u83 83),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z519 12),Z4314,(R (R Z7501 u28 28) u88 88),(R u12 Z519 12)⟩,⟨(R u29 Z1483 29),Z5220,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2384 45),Z5751,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3211,(R Z6550 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4499 u56 56) u120 120),(R (R Z7638 u28 28) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5368,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),Z5942,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,(R Z6767 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3771,(R Z7008 u64 64),(R u65 Z66 65)⟩,⟨Z1128,Z4686,Z1128,Z1128⟩,⟨Z1953,Z5541,Z1953,Z1953⟩,⟨(R Z2835 u120 120),(R Z6194 u98 98),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z320,Z4179,(R Z7264 u64 64),Z320⟩,⟨Z1352,Z5133,Z1352,Z1352⟩,⟨Z2241,Z5657,Z2241,Z2241⟩,⟨Z3046,(R Z6444 u83 83),Z3046,Z3046⟩⟩,⟨⟨(R Z562 u76 76),Z4362,(R Z7522 u98 98),(R Z562 u76 76)⟩,⟨(R u93 Z1499 93),Z5249,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5785 u56 56) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3296,Z6590,Z3296,Z3296⟩⟩,⟨⟨Z922,Z4543,(R Z7675 u88 88),Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5404 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R Z5992 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3527,(R Z6810 u83 83),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,Z7091,(R u65 Z116 65)⟩,⟨Z1160,(R (R Z4718 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1998,(R (R Z5573 u56 56) u120 120),Z1998,Z1998⟩,⟨(R Z2967 u42 42),Z6270,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4216,(R (R Z7332 u28 28) u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1383 u28 28),(R (R Z5161 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2314 109),Z5696,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3087,(R Z6478 u88 88),Z3087,Z3087⟩⟩,⟨⟨Z688,Z4398,(R Z7545 u64 64),Z688⟩,⟨(R u93 Z1531 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),Z5815,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3320,Z6666,Z3320,Z3320⟩⟩,⟨⟨Z959,(R (R Z4574 u56 56) u120 120),(R (R Z7722 u28 28) u64 64),Z959⟩,⟨(R Z1812 u103 103),Z5453,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2669,Z6030,Z2669,Z2669⟩,⟨Z3591,(R Z6834 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z6887,(R u65 Z20 65)⟩,⟨(R (R Z1037 u83 83) u88 88),(R (R Z4608 u56 56) u120 120),(R (R Z7767 u64 64) u98 98),(R (R Z1037 u83 83) u88 88)⟩,⟨(R u44 Z1833 44),(R (R Z5503 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2751,Z6094,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R Z7151 u64 64),(R u65 Z239 65)⟩,⟨(R u29 Z1255 29),Z5082,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5607,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2992 106),Z6382,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z491,Z4266,(R Z7376 u64 64),Z491⟩,⟨Z1454,Z5190,Z1454,Z1454⟩,⟨(R u45 Z2339 45),(R Z5726 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3181 u64 64),(R Z6524 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z776,(R (R Z4454 u56 56) u120 120),(R Z7597 u83 83),Z776⟩,⟨(R u93 Z1582 93),Z5313,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),(R (R Z5865 u56 56) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,Z6742,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R Z6965 u83 83),(R u1 Z37 1)⟩,⟨Z1098,(R (R (R Z4635 u56 56) u103 103) u120 120),Z1098,Z1098⟩,⟨Z1871,Z5526,Z1871,Z1871⟩,⟨Z2785,Z6150,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z286 72),Z4146,(R Z7235 u88 88),(R u72 Z286 72)⟩,⟨(R Z1333 u28 28),Z5109,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2203,(R (R Z5639 u56 56) u120 120),Z2203,Z2203⟩,⟨Z3031,(R Z6414 u83 83),Z3031,Z3031⟩⟩,⟨⟨Z528,Z4326,(R Z7506 u88 88),Z528⟩,⟨(R u93 Z1487 93),Z5226,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3235 u64 64),(R Z6558 u98 98),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4511,(R (R (R Z7642 u28 28) u64 64) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1638 80),(R (R Z5378 u56 56) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2577 49),Z5958,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3493,Z6771,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z7039,Z88⟩,⟨(R Z1142 u88 88),(R (R Z4694 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1973 u98 98),(R Z5551 u103 103),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2839 u103 103),Z6214,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z324 u8 8),Z4187,(R Z7308 u88 88),(R Z324 u8 8)⟩,⟨Z1356,Z5139,Z1356,Z1356⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5664 u103 103),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3050,(R (R Z6450 u28 28) u88 88),Z3050,Z3050⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4369,Z7531,(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1503 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2476 80),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3303,Z6606,Z3303,Z3303⟩⟩,⟨⟨Z927,Z4551,(R (R Z7686 u64 64) u88 88),Z927⟩,⟨(R Z1734 u42 42),(R (R Z5413 u56 56) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2628,Z6000,Z2628,Z2628⟩,⟨Z3542,(R (R Z6817 u64 64) u83 83),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3850,(R (R Z7095 u83 83) u88 88),(R u65 Z129 65)⟩,⟨Z1167,Z4723,Z1167,Z1167⟩,⟨Z2030,(R (R Z5577 u56 56) u120 120),Z2030,Z2030⟩,⟨(R Z2972 u42 42),(R Z6290 u64 64),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4224 u103 103),(R (R Z7342 u64 64) u88 88),(R u72 Z392 72)⟩,⟨Z1396,(R Z5167 u103 103),Z1396,Z1396⟩,⟨(R u109 Z2318 109),(R (R Z5702 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3096,(R Z6486 u88 88),Z3096,Z3096⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4407 u56 56) u120 120),Z7562,(R Z695 u16 16)⟩,⟨(R u93 Z1535 93),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),(R Z5825 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3327,Z6674,Z3327,Z3327⟩⟩,⟨⟨Z990,Z4580,(R (R Z7731 u28 28) u64 64),Z990⟩,⟨(R Z1817 u103 103),Z5463,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2676 u120 120),Z6048,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3613,(R Z6842 u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,Z6927,(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z4614,(R Z7775 u64 64),(R u29 Z1044 29)⟩,⟨Z1837,Z5508,Z1837,Z1837⟩,⟨(R Z2757 u56 56),(R Z6118 u83 83),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z256,Z3886,(R Z7177 u28 28),Z256⟩,⟨(R u93 Z1281 93),Z5087,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),Z5615,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3005,Z6390,Z3005,Z3005⟩⟩,⟨⟨(R u106 Z503 106),Z4280,(R (R Z7490 u28 28) u83 83),(R u106 Z503 106)⟩,⟨(R Z1463 u76 76),Z5198,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5740,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3197,(R (R Z6530 u28 28) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4466,(R Z7620 u83 83),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R (R Z5870 u56 56) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3455,(R Z6751 u83 83),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R Z6979 u88 88),(R u1 Z41 1)⟩,⟨Z1108,(R Z4643 u103 103),Z1108,Z1108⟩,⟨(R u109 Z1917 109),Z5530,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2802,Z6180,Z2802,Z2802⟩⟩,⟨⟨Z290,(R Z4159 u103 103),(R Z7244 u28 28),Z290⟩,⟨Z1343,Z5114,Z1343,Z1343⟩,⟨Z2231,Z5644,Z2231,Z2231⟩,⟨Z3035,(R Z6426 u83 83),Z3035,Z3035⟩⟩,⟨⟨Z554,(R Z4338 u103 103),(R (R Z7511 u64 64) u88 88),Z554⟩,⟨(R u93 Z1491 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),Z5776,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3258,(R (R Z6566 u64 64) u98 98),Z3258,Z3258⟩⟩,⟨⟨Z897,(R Z4522 u103 103),(R (R (R Z7651 u64 64) u88 88) u98 98),Z897⟩,⟨Z1645,(R Z5382 u103 103),Z1645,Z1645⟩,⟨(R u49 Z2587 49),Z5976,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3500,(R Z6796 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R Z7067 u64 64),(R u1 Z92 1)⟩,⟨Z1146,Z4702,Z1146,Z1146⟩,⟨Z1980,Z5557,Z1980,Z1980⟩,⟨(R u49 Z2902 49),(R Z6246 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z331 72),Z4198,Z7314,(R u72 Z331 72)⟩,⟨Z1360,Z5147,Z1360,Z1360⟩,⟨(R u44 (R Z2263 u42 42) 44),(R (R Z5676 u56 56) u120 120),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u44 Z3055 44),(R Z6458 u88 88),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z618,Z4381,Z7536,Z618⟩,⟨(R u29 Z1507 29),Z5262,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),(R (R Z5803 u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3312 u120 120),Z6614,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z932,(R Z4557 u103 103),(R (R Z7691 u28 28) u98 98),Z932⟩,⟨Z1765,(R (R Z5427 u56 56) u120 120),Z1765,Z1765⟩,⟨(R Z2651 u56 56),Z6014,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3560,(R Z6823 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3856,(R Z7110 u88 88),(R Z164 u8 8)⟩,⟨(R (R Z1197 u83 83) u88 88),Z4730,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2041,(R (R Z5582 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u106 Z2978 106),(R Z6354 u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z406,(R (R Z4239 u56 56) u120 120),(R Z7348 u28 28),Z406⟩,⟨Z1409,(R Z5171 u103 103),Z1409,Z1409⟩,⟨(R u109 Z2322 109),Z5706,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3102 u108 108),(R (R Z6492 u64 64) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z722,Z4418,(R (R Z7572 u83 83) u88 88),Z722⟩,⟨(R u29 Z1554 29),Z5298,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,Z6690,Z3339,Z3339⟩⟩,⟨⟨Z996,Z4587,(R (R Z7740 u64 64) u98 98),Z996⟩,⟨Z1821,Z5471,Z1821,Z1821⟩,⟨(R Z2680 u120 120),(R Z6058 u28 28),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3617,(R (R Z6847 u64 64) u98 98),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z6857,(R u1 Z5 1)⟩,⟨Z1008,Z4599,(R Z7746 u98 98),Z1008⟩,⟨(R u44 Z1826 44),Z5480,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2713 113),Z6072,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z183,Z3873,(R (R Z7127 u28 28) u64 64),Z183⟩,⟨Z1203,(R Z5065 u103 103),Z1203,Z1203⟩,⟨Z2067,Z5593,Z2067,Z2067⟩,⟨Z2985,(R Z6364 u98 98),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z441 65),Z4250,(R Z7356 u98 98),(R u65 Z441 65)⟩,⟨Z1441,Z5182,Z1441,Z1441⟩,⟨(R u109 Z2328 109),Z5716,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6502 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4432,(R (R Z7584 u28 28) u83 83),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z5304,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R (R Z5857 u56 56) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,(R Z6712 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R Z6949 u98 98),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z4620,Z7806,(R u93 Z1077 93)⟩,⟨Z1863,(R (R Z5517 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2778,(R Z6130 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z275 72),Z4130,(R Z7204 u28 28),(R u72 Z275 72)⟩,⟨(R u93 Z1299 93),(R (R Z5098 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5624,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3020,(R Z6400 u64 64),Z3020,Z3020⟩⟩,⟨⟨(R u12 Z513 12),Z4306,(R Z7497 u83 83),(R u12 Z513 12)⟩,⟨(R u29 Z1475 29),Z5212,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2365 109),(R (R Z5748 u56 56) u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3207,(R Z6540 u98 98),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4491,(R (R (R Z7633 u28 28) u88 88) u98 98),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1606,(R (R Z5336 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2552 113),(R Z5915 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,Z6756,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R Z6995 u98 98),(R u65 Z62 65)⟩,⟨Z1119,(R (R Z4680 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1940,Z5536,Z1940,Z1940⟩,⟨Z2828,(R Z6190 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z300,(R (R Z4175 u56 56) u120 120),(R (R Z7256 u64 64) u98 98),Z300⟩,⟨Z1348,Z5126,Z1348,Z1348⟩,⟨(R Z2238 u108 108),Z5651,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3043,(R Z6438 u83 83),Z3043,Z3043⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4354 u56 56) u120 120),(R Z7517 u28 28),(R Z559 u76 76)⟩,⟨(R u93 Z1496 93),(R Z5239 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2424 109),Z5782,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3291,Z6580,Z3291,Z3291⟩⟩,⟨⟨Z908,(R (R Z4539 u56 56) u120 120),(R Z7663 u88 88),Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R Z5986 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3517,(R (R Z6807 u28 28) u83 83),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,Z7086,(R u1 Z103 1)⟩,⟨Z1154,(R (R Z4714 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1987,(R Z5564 u103 103),Z1987,Z1987⟩,⟨Z2946,(R Z6256 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z380 72),Z4212,(R Z7323 u83 83),(R u72 Z380 72)⟩,⟨Z1380,(R (R Z5153 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u45 Z2305 45),(R Z5685 u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3082,(R Z6472 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4388,Z7542,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5275,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),(R (R Z5812 u56 56) u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3317,Z6658,Z3317,Z3317⟩⟩,⟨⟨Z954,Z4567,(R Z7706 u28 28),Z954⟩,⟨Z1799,(R (R Z5439 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2663,Z6024,Z2663,Z2663⟩,⟨Z3574,(R Z6830 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,Z6869,(R u1 Z14 1)⟩,⟨Z1031,(R (R Z4605 u56 56) u120 120),(R Z7757 u98 98),Z1031⟩,⟨Z1830,(R (R Z5495 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2734,Z6086,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R (R Z7136 u64 64) u98 98),(R u1 Z195 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5074,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2083,Z5599,Z2083,Z2083⟩,⟨(R u106 Z2989 106),Z6368,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z460 12),Z4258,(R Z7369 u64 64),(R u12 Z460 12)⟩,⟨Z1448,(R (R Z5187 u56 56) u120 120),Z1448,Z1448⟩,⟨(R u45 Z2333 45),Z5722,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3158,(R Z6518 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z757 80),Z4446,(R (R Z7589 u83 83) u98 98),(R u80 Z757 80)⟩,⟨(R u29 Z1569 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),Z5861,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3385,(R Z6735 u83 83),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3704,Z6956,(R u65 Z34 65)⟩,⟨Z1091,(R Z4630 u103 103),(R Z7814 u64 64),Z1091⟩,⟨(R (R Z1868 u98 98) u108 108),Z5522,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2782 u120 120),Z6140,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z283,Z4139,(R (R Z7216 u28 28) u83 83),Z283⟩,⟨(R Z1328 u28 28),Z5103,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u44 Z2197 44),(R Z5629 u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3028,(R (R Z6408 u28 28) u83 83),Z3028,Z3028⟩⟩,⟨⟨(R u12 Z522 12),Z4316,(R (R Z7502 u88 88) u98 98),(R u12 Z522 12)⟩,⟨(R u93 Z1484 93),Z5222,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),Z5752,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),(R Z6552 u98 98),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4502,(R (R Z7639 u28 28) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5374 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2574 u98 98),Z5946,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3488,(R Z6768 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,Z7010,(R u65 Z67 65)⟩,⟨Z1131,Z4687,Z1131,Z1131⟩,⟨Z1966,(R Z5543 u103 103),Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6196 u98 98),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4180,Z7266,(R Z321 u8 8)⟩,⟨Z1353,(R (R Z5134 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5658,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3047,(R (R Z6445 u64 64) u83 83),Z3047,Z3047⟩⟩,⟨⟨(R Z563 u76 76),Z4364,(R Z7523 u98 98),(R Z563 u76 76)⟩,⟨Z1500,(R Z5250 u103 103),Z1500,Z1500⟩,⟨Z2469,Z5787,Z2469,Z2469⟩,⟨Z3297,Z6594,Z3297,Z3297⟩⟩,⟨⟨Z923,Z4546,(R (R Z7677 u64 64) u88 88),Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5408 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),Z5994,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3528,(R Z6812 u83 83),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3845,Z7092,(R u65 Z118 65)⟩,⟨Z1161,(R (R Z4719 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1999,Z5574,Z1999,Z1999⟩,⟨(R Z2969 u42 42),Z6274,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u72 Z386 72),Z4220,(R Z7335 u88 88),(R u72 Z386 72)⟩,⟨Z1390,Z5162,Z1390,Z1390⟩,⟨(R u109 Z2315 109),(R (R Z5698 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3089,(R Z6480 u88 88),Z3089,Z3089⟩⟩,⟨⟨Z689,Z4399,Z7553,Z689⟩,⟨(R u93 Z1532 93),Z5282,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z5816,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3321,Z6668,Z3321,Z3321⟩⟩,⟨⟨Z960,(R (R Z4575 u56 56) u120 120),(R (R Z7726 u28 28) u64 64),Z960⟩,⟨(R Z1813 u103 103),Z5458,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2670,Z6034,Z2670,Z2670⟩,⟨Z3594,(R (R Z6838 u28 28) u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z6900 u64 64),(R u65 Z21 65)⟩,⟨(R (R Z1038 u83 83) u88 88),Z4610,Z7770,(R (R Z1038 u83 83) u88 88)⟩,⟨Z1834,(R (R Z5504 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2752,(R Z6100 u64 64),Z2752,Z2752⟩⟩,⟨⟨Z244,Z3882,(R Z7162 u64 64),Z244⟩,⟨(R u29 Z1261 29),Z5083,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5608,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2994,Z6384,Z2994,Z2994⟩⟩,⟨⟨(R u106 Z492 106),Z4274,(R Z7387 u64 64),(R u106 Z492 106)⟩,⟨Z1457,Z5191,Z1457,Z1457⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z5727 u103 103),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3182 u64 64),(R Z6525 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4455 u56 56) u120 120),(R Z7606 u83 83),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1583 93),Z5318,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),Z5867,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3451,Z6744,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R (R Z6970 u64 64) u83 83),(R u1 Z38 1)⟩,⟨Z1101,(R (R (R Z4636 u56 56) u103 103) u120 120),Z1101,Z1101⟩,⟨(R u45 Z1873 45),Z5527,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2786 u120 120),Z6154,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u72 Z287 72),Z4147,(R (R Z7237 u64 64) u88 88),(R u72 Z287 72)⟩,⟨Z1335,Z5110,Z1335,Z1335⟩,⟨Z2209,Z5640,Z2209,Z2209⟩,⟨Z3032,(R Z6416 u83 83),Z3032,Z3032⟩⟩,⟨⟨Z531,Z4327,(R Z7508 u88 88),Z531⟩,⟨(R u93 Z1488 93),(R Z5227 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),(R Z5766 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3237,(R Z6560 u98 98),Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4514,(R (R Z7643 u88 88) u98 98),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1639,Z5379,Z1639,Z1639⟩,⟨(R u49 Z2578 49),Z5962,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3495,(R Z6778 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R Z7042 u28 28),(R u1 Z89 1)⟩,⟨(R Z1143 u88 88),(R (R Z4695 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1974,Z5554,Z1974,Z1974⟩,⟨Z2893,Z6218,Z2893,Z2893⟩⟩,⟨⟨(R Z325 u8 8),Z4190,(R Z7309 u28 28),(R Z325 u8 8)⟩,⟨Z1357,Z5142,Z1357,Z1357⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5666,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3051,(R (R Z6452 u28 28) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4370,Z7533,(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1504 29),Z5255,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2477 80),(R Z5793 u103 103),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3306,Z6608,Z3306,Z3306⟩⟩,⟨⟨Z929,Z4552,(R (R Z7687 u64 64) u88 88),Z929⟩,⟨Z1735,Z5419,Z1735,Z1735⟩,⟨Z2648,Z6006,Z2648,Z2648⟩,⟨Z3545,(R (R Z6818 u28 28) u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3852,(R Z7101 u83 83),(R Z139 u83 83)⟩,⟨Z1172,Z4724,Z1172,Z1172⟩,⟨Z2031,Z5578,Z2031,Z2031⟩,⟨Z2973,(R Z6292 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4231,(R (R Z7343 u28 28) u98 98),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1402,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1402,Z1402⟩,⟨(R u109 Z2319 109),(R (R Z5703 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3099 u108 108),(R Z6488 u88 88),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z696,(R (R Z4408 u56 56) u120 120),(R Z7565 u64 64),Z696⟩,⟨(R u93 Z1536 93),(R Z5289 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2510 113),(R Z5827 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,Z6678,Z3328,Z3328⟩⟩,⟨⟨Z992,Z4582,(R Z7733 u98 98),Z992⟩,⟨Z1818,Z5464,Z1818,Z1818⟩,⟨(R Z2677 u120 120),(R Z6050 u83 83),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3614,(R Z6843 u98 98),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z6931 u64 64),(R u65 Z25 65)⟩,⟨(R u29 Z1057 29),Z4615,(R Z7786 u64 64),(R u29 Z1057 29)⟩,⟨(R u44 Z1838 44),Z5509,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2768,(R Z6122 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z265,Z3927,Z7180,Z265⟩,⟨(R u93 Z1286 93),Z5088,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2172 106),(R Z5617 u103 103),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3006,Z6394,Z3006,Z3006⟩⟩,⟨⟨(R u106 Z504 106),Z4290,(R (R Z7491 u83 83) u98 98),(R u106 Z504 106)⟩,⟨(R Z1464 u76 76),Z5199,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5741,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3198,(R (R Z6532 u28 28) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4467,(R (R Z7622 u64 64) u83 83),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1593 93),Z5330,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R (R Z5871 u56 56) u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,(R Z6752 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R (R Z6981 u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z1109,(R Z4647 u103 103),Z1109,Z1109⟩,⟨(R Z1920 u103 103),Z5531,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2804,(R Z6182 u83 83),Z2804,Z2804⟩⟩,⟨⟨Z291,Z4166,(R (R Z7247 u28 28) u64 64),Z291⟩,⟨Z1344,(R Z5119 u103 103),Z1344,Z1344⟩,⟨Z2232,Z5646,Z2232,Z2232⟩,⟨Z3037,(R Z6428 u83 83),Z3037,Z3037⟩⟩,⟨⟨Z555,(R Z4340 u103 103),(R (R Z7512 u28 28) u98 98),Z555⟩,⟨(R u93 Z1492 93),Z5232,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z5777,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3259,(R (R Z6568 u64 64) u98 98),Z3259,Z3259⟩⟩,⟨⟨Z900,Z4530,(R Z7652 u88 88),Z900⟩,⟨(R u80 Z1648 80),Z5385,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2588 49),(R Z5978 u83 83),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3501,Z6798,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,(R Z7082 u83 83),(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),Z4706,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1981,Z5558,Z1981,Z1981⟩,⟨(R u49 Z2907 49),(R Z6248 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z332 72),Z4202,Z7318,(R u72 Z332 72)⟩,⟨Z1374,Z5148,Z1374,Z1374⟩,⟨(R u45 Z2297 45),Z5678,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3060 44),(R Z6460 u88 88),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4382,Z7537,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5263,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2491 49),(R (R Z5807 u56 56) u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3313,Z6616,Z3313,Z3313⟩⟩,⟨⟨Z933,(R Z4558 u103 103),(R (R (R Z7696 u28 28) u64 64) u98 98),Z933⟩,⟨Z1770,Z5429,Z1770,Z1770⟩,⟨Z2652,Z6016,Z2652,Z2652⟩,⟨Z3563,(R Z6825 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3857,(R Z7112 u88 88),(R u72 Z173 72)⟩,⟨(R Z1198 u88 88),Z4731,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5583 u56 56) u120 120),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2979,(R Z6356 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4240 u56 56) u120 120),(R Z7351 u28 28),(R u1 Z414 1)⟩,⟨(R Z1410 u83 83),Z5178,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2323 109),(R Z5709 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3104 u108 108),(R (R Z6494 u28 28) u98 98),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z724,Z4419,(R (R Z7575 u83 83) u88 88),Z724⟩,⟨(R u29 Z1555 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3351,Z6692,Z3351,Z3351⟩⟩,⟨⟨Z999,Z4588,(R Z7742 u98 98),Z999⟩,⟨Z1822,(R Z5473 u103 103),Z1822,Z1822⟩,⟨Z2681,(R Z6062 u98 98),Z2681,Z2681⟩,⟨Z3618,Z6848,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,Z6859,(R u1 Z8 1)⟩,⟨(R Z1015 u28 28),Z4600,(R (R Z7747 u64 64) u98 98),(R Z1015 u28 28)⟩,⟨(R u44 Z1827 44),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2719 113),Z6078,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3874,(R Z7128 u98 98),(R u72 Z186 72)⟩,⟨Z1206,Z5067,Z1206,Z1206⟩,⟨(R u72 Z2069 72),(R (R Z5594 u56 56) u120 120),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u106 Z2986 106),Z6365,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4251,(R (R Z7361 u64 64) u98 98),(R u65 Z446 65)⟩,⟨Z1443,(R (R Z5183 u56 56) u120 120),Z1443,Z1443⟩,⟨Z2329,(R Z5717 u103 103),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6504 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z750,Z4434,(R (R Z7586 u28 28) u83 83),Z750⟩,⟨(R u29 Z1566 29),Z5305,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),(R (R Z5858 u56 56) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3375,(R Z6718 u83 83),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,Z6950,(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),(R Z4626 u103 103),(R Z7807 u64 64),(R u93 Z1082 93)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5518,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2779,(R Z6132 u98 98),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z276 72),Z4134,Z7206,(R u72 Z276 72)⟩,⟨Z1307,Z5099,Z1307,Z1307⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5626 u103 103),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3021,(R (R Z6402 u83 83) u88 88),Z3021,Z3021⟩⟩,⟨⟨(R u12 Z515 12),Z4310,(R Z7498 u83 83),(R u12 Z515 12)⟩,⟨(R u29 Z1476 29),(R Z5214 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,(R (R Z5749 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3208,(R Z6546 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z830,Z4494,(R (R Z7634 u28 28) u88 88),Z830⟩,⟨(R (R Z1627 u16 16) u28 28),Z5343,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2553 113),Z5938,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3464,(R Z6763 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R (R Z7000 u64 64) u98 98),(R u65 Z63 65)⟩,⟨Z1120,Z4683,Z1120,Z1120⟩,⟨Z1943,Z5537,Z1943,Z1943⟩,⟨Z2831,(R Z6191 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z314,(R (R Z4176 u56 56) u120 120),Z7257,Z314⟩,⟨Z1349,(R Z5130 u103 103),Z1349,Z1349⟩,⟨(R Z2239 u108 108),Z5652,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3044,(R Z6440 u83 83),Z3044,Z3044⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4356 u56 56) u120 120),(R Z7520 u28 28),(R Z560 u76 76)⟩,⟨(R u93 Z1497 93),Z5242,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R (R Z5783 u56 56) u120 120),Z2435,Z2435⟩,⟨Z3293,Z6582,Z3293,Z3293⟩⟩,⟨⟨Z920,(R (R Z4540 u56 56) u120 120),(R Z7664 u88 88),Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5395 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R Z5988 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3522,(R (R Z6808 u83 83) u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,Z7087,(R u1 Z104 1)⟩,⟨Z1155,(R (R Z4715 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1990,(R Z5565 u103 103),Z1990,Z1990⟩,⟨Z2959,Z6258,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4214,(R Z7330 u83 83),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1381 u28 28),Z5155,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2312 45),Z5693,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3083,(R Z6474 u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4390 u103 103),Z7543,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5276,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2498 49),(R (R Z5813 u56 56) u120 120),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3318,Z6660,Z3318,Z3318⟩⟩,⟨⟨Z957,Z4568,(R Z7707 u28 28),Z957⟩,⟨Z1800,(R (R Z5450 u56 56) u120 120),Z1800,Z1800⟩,⟨Z2664,(R Z6026 u64 64),Z2664,Z2664⟩,⟨Z3575,(R Z6831 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z6871,(R u1 Z18 1)⟩,⟨Z1035,(R (R Z4606 u56 56) u120 120),(R (R Z7758 u64 64) u98 98),Z1035⟩,⟨Z1831,Z5496,Z1831,Z1831⟩,⟨Z2742,Z6088,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z200 1),Z3879,Z7146,(R u1 Z200 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5079,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2107 u42 42),Z5602,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2990,Z6378,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z470 12),Z4260,Z7371,(R u12 Z470 12)⟩,⟨Z1450,(R (R Z5188 u56 56) u120 120),Z1450,Z1450⟩,⟨(R u45 Z2337 45),Z5723,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3175,(R Z6520 u28 28),Z3175,Z3175⟩⟩,⟨⟨(R u80 Z758 80),Z4447,(R (R Z7591 u83 83) u98 98),(R u80 Z758 80)⟩,⟨(R u93 Z1580 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R (R Z5863 u56 56) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3390,(R Z6736 u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R Z6958 u64 64),Z35⟩,⟨Z1095,(R (R (R Z4633 u56 56) u103 103) u120 120),Z7849,Z1095⟩,⟨(R Z1869 u108 108),Z5523,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2783 u120 120),Z6146,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z284 72),Z4142,(R (R Z7227 u28 28) u88 88),(R u72 Z284 72)⟩,⟨(R Z1329 u28 28),Z5106,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u44 Z2198 44),(R Z5630 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3029,(R (R Z6410 u83 83) u98 98),Z3029,Z3029⟩⟩,⟨⟨Z524,Z4318,(R Z7503 u88 88),Z524⟩,⟨(R u93 Z1485 93),Z5224,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R (R Z5757 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3233 u64 64),(R Z6554 u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4506,(R (R Z7640 u28 28) u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5376,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2575,(R Z5950 u64 64),Z2575,Z2575⟩,⟨Z3489,(R Z6769 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R Z7015 u64 64),(R u65 Z69 65)⟩,⟨Z1139,Z4690,Z1139,Z1139⟩,⟨(R Z1971 u98 98),Z5545,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6198,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z322 u8 8),Z4182,(R Z7271 u64 64),(R Z322 u8 8)⟩,⟨Z1354,Z5135,Z1354,Z1354⟩,⟨(R u44 Z2250 44),(R (R Z5659 u56 56) u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3048,(R (R Z6446 u64 64) u83 83),Z3048,Z3048⟩⟩,⟨⟨Z564,Z4366,(R Z7525 u98 98),Z564⟩,⟨(R u29 Z1501 29),Z5252,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2470 80),Z5788,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3300,(R Z6598 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z924,Z4547,(R (R Z7684 u64 64) u88 88),Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5410,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),Z5996,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3531,(R Z6814 u83 83),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,Z7093,(R u65 Z125 65)⟩,⟨Z1164,(R (R Z4720 u56 56) u120 120),Z1164,Z1164⟩,⟨Z2001,Z5575,Z2001,Z2001⟩,⟨(R Z2970 u42 42),Z6278,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4222 u103 103),(R Z7337 u88 88),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1392,Z5163,Z1392,Z1392⟩,⟨(R u109 Z2316 109),Z5699,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3091,(R Z6482 u88 88),Z3091,Z3091⟩⟩,⟨⟨(R Z692 u16 16),Z4402,Z7554,(R Z692 u16 16)⟩,⟨(R u93 Z1533 93),Z5284,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R Z5823 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R Z6670 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z962,(R (R Z4576 u56 56) u120 120),(R Z7727 u28 28),Z962⟩,⟨(R Z1814 u103 103),(R (R Z5460 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2674,Z6038,Z2674,Z2674⟩,⟨Z3595,(R Z6839 u98 98),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,Z6918,(R u65 Z22 65)⟩,⟨(R (R Z1040 u83 83) u88 88),Z4611,Z7771,(R (R Z1040 u83 83) u88 88)⟩,⟨(R u44 Z1835 44),(R (R Z5505 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2754,Z6106,Z2754,Z2754⟩⟩,⟨⟨Z247,Z3883,(R Z7169 u64 64),Z247⟩,⟨(R u29 Z1267 29),(R (R Z5084 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),Z5612,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z6386,Z2999,Z2999⟩⟩,⟨⟨(R u106 Z495 106),Z4275,(R Z7391 u64 64),(R u106 Z495 106)⟩,⟨(R Z1460 u76 76),Z5192,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2357 109),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3183,(R Z6526 u28 28),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z807 80),Z4458,(R Z7607 u83 83),(R u80 Z807 80)⟩,⟨(R u93 Z1590 93),(R Z5319 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z5868,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,Z6746,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R (R Z6971 u28 28) u88 88),(R u1 Z39 1)⟩,⟨Z1105,(R Z4640 u103 103),Z1105,Z1105⟩,⟨(R u109 Z1905 109),(R (R Z5528 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z6156,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z288 72),Z4151,(R (R Z7238 u28 28) u98 98),(R u72 Z288 72)⟩,⟨Z1336,(R (R Z5111 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2229,Z5642,Z2229,Z2229⟩,⟨Z3033,(R Z6418 u83 83),Z3033,Z3033⟩⟩,⟨⟨Z550,Z4334,(R Z7509 u88 88),Z550⟩,⟨(R u93 Z1489 93),Z5229,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2396 45),Z5774,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3242,(R Z6562 u98 98),Z3242,Z3242⟩⟩,⟨⟨Z883,Z4518,(R (R Z7644 u88 88) u98 98),Z883⟩,⟨(R u80 Z1642 80),Z5380,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2579 49),Z5966,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3496,(R Z6794 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,Z7054,(R u1 Z90 1)⟩,⟨(R Z1144 u88 88),(R (R Z4696 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1975 u98 98),(R (R Z5555 u56 56) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u49 Z2895 49),Z6238,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z328 72),Z4194,Z7311,(R u72 Z328 72)⟩,⟨Z1358,(R (R Z5144 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z5668 u56 56) u120 120),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3052,(R (R Z6454 u88 88) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4374,Z7534,(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1505 29),Z5257,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2481 80),(R Z5794 u103 103),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3309,Z6610,Z3309,Z3309⟩⟩,⟨⟨Z930,Z4555,(R (R Z7688 u28 28) u98 98),Z930⟩,⟨(R Z1736 u42 42),Z5422,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2649 u56 56),Z6008,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3546,(R (R Z6819 u88 88) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R (R Z7106 u64 64) u83 83),Z141⟩,⟨(R (R Z1195 u83 83) u88 88),Z4726,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2032,Z5580,Z2032,Z2032⟩,⟨(R u106 Z2975 106),(R Z6350 u83 83),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4234,(R Z7344 u28 28),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1407 u83 83),(R Z5169 u103 103),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2320 109),(R (R Z5704 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3100,(R (R Z6489 u64 64) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u80 Z708 80),Z4410,(R (R (R Z7567 u28 28) u83 83) u88 88),(R u80 Z708 80)⟩,⟨Z1552,(R Z5290 u103 103),Z1552,Z1552⟩,⟨(R u113 Z2511 113),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,Z6682,Z3335,Z3335⟩⟩,⟨⟨Z993,Z4583,(R Z7735 u98 98),Z993⟩,⟨Z1819,(R Z5465 u103 103),Z1819,Z1819⟩,⟨Z2678,(R Z6054 u88 88),Z2678,Z2678⟩,⟨Z3615,(R Z6845 u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,(R Z6946 u83 83),(R u65 Z26 65)⟩,⟨Z1065,Z4616,(R Z7793 u64 64),Z1065⟩,⟨Z1850,Z5512,Z1850,Z1850⟩,⟨Z2769,(R Z6124 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z267,Z3963,(R Z7187 u64 64),Z267⟩,⟨(R u93 Z1287 93),Z5093,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5620,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3009,Z6396,Z3009,Z3009⟩⟩,⟨⟨(R u106 Z505 106),Z4294,(R Z7492 u83 83),(R u106 Z505 106)⟩,⟨(R Z1465 u76 76),(R (R Z5204 u56 56) u120 120),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5742,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3199,(R Z6534 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4468,(R (R Z7629 u64 64) u83 83),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1594 93),Z5331,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),Z5872,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,(R Z6753 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R Z6987 u28 28),(R u1 Z43 1)⟩,⟨Z1111,(R Z4648 u103 103),Z1111,Z1111⟩,⟨Z1924,Z5532,Z1924,Z1924⟩,⟨Z2807,(R Z6186 u88 88),Z2807,Z2807⟩⟩,⟨⟨Z292,Z4167,(R Z7248 u98 98),Z292⟩,⟨Z1345,Z5121,Z1345,Z1345⟩,⟨Z2235,(R (R Z5647 u56 56) u120 120),Z2235,Z2235⟩,⟨Z3038,(R Z6430 u83 83),Z3038,Z3038⟩⟩,⟨⟨Z556,Z4346,(R Z7513 u28 28),Z556⟩,⟨(R u93 Z1493 93),Z5233,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z5778,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3260,Z6570,Z3260,Z3260⟩⟩,⟨⟨Z905,Z4531,(R (R Z7659 u64 64) u88 88),Z905⟩,⟨(R u80 Z1651 80),(R (R Z5386 u56 56) u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2589 49),(R Z5980 u83 83),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3505,Z6803,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R Z7083 u88 88),(R u1 Z100 1)⟩,⟨Z1148,(R (R Z4710 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1983,(R Z5560 u103 103),Z1983,Z1983⟩,⟨(R u113 Z2921 113),(R Z6250 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4204,(R Z7319 u64 64),(R u72 Z334 72)⟩,⟨Z1375,(R Z5149 u103 103),Z1375,Z1375⟩,⟨(R u45 Z2299 45),Z5679,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u44 Z3066 44),(R Z6462 u88 88),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4383,(R Z7538 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),Z5808,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3314 u120 120),(R Z6628 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z934,(R Z4559 u103 103),(R Z7697 u28 28),Z934⟩,⟨Z1787,Z5430,Z1787,Z1787⟩,⟨(R Z2653 u56 56),Z6018,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3564,(R Z6826 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3861,(R Z7113 u88 88),(R u72 Z174 72)⟩,⟨(R (R Z1199 u83 83) u88 88),Z4732,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R (R Z2054 u8 8) u56 56),Z5584,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u106 Z2982 106),(R Z6358 u28 28),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4242,(R (R Z7352 u28 28) u64 64),(R u1 Z415 1)⟩,⟨(R Z1411 u83 83),(R (R Z5179 u56 56) u120 120),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u109 Z2324 109),Z5711,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,(R (R Z6496 u28 28) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z745 u16 16),Z4422,(R (R Z7576 u83 83) u88 88),(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),Z5300,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R (R Z5853 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3352,Z6694,Z3352,Z3352⟩⟩,⟨⟨Z1001,(R Z4590 u103 103),(R Z7743 u98 98),Z1001⟩,⟨(R u44 Z1823 44),(R (R Z5477 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2682 49),(R Z6064 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,Z6850,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37286 ok37286)
