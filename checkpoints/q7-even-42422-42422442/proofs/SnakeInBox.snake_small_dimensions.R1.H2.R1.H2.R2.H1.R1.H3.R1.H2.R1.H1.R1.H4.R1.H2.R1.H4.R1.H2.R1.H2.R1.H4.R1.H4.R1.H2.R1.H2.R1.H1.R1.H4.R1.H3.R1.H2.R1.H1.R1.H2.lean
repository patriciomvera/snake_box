import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s37660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228357187) (lf 135253889826896) (lf 57349)) (node (lf 8191210140077751713934) (lf 6420241649148895789096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259987013) (lf 1130494776001740822) (lf 57729259987013) (lf 57729259987013)) (node (lf 140753462198480) (lf 6789149491433807593480) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 40133852209159) (lf 123157383241780) (lf 9445624769733565399078) (lf 40133852209159)) (node (lf 128105521160359) (lf 1008905284254859310) (lf 128105521160359) (lf 128105521160359)) (node (lf 134704470204565) (lf 1130534359360454692) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720445434923499582) (lf 118756651761676) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 87420906365063) (lf 1008898685171728400) (lf 8560181070686570725444) (lf 87420906365063)) (node (lf 16308920467) (lf 1130480481410842632) (lf 16308920467) (lf 16308920467)) (node (lf 123710025179345) (lf 1130537659237564472) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309861) (lf 7674521155976508391444) (lf 3309861) (lf 3309861))) (node (node (lf 17044108140563) (lf 116559508111400) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953559221) (lf 1071941932861472780) (lf 12953559221) (lf 12953559221)) (node (lf 16577798375) (lf 1108013062084804712) (lf 16577798375) (lf 16577798375)) (node (lf 3195253) (lf 8560262110191096102934) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1335435) (lf 123156242350110) (lf 140753863966836) (lf 1335435)) (node (lf 99517145063557) (lf 918833291304796200) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874249) (lf 1130534358420930582) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547861) (lf 1098953083654111240) (lf 16443547861) (lf 16443547861))) (node (node (lf 92918464454789) (lf 116561117995072) (lf 1044936275599491120) (lf 92918464454789)) (node (lf 11745452171) (lf 12080185396) (lf 11745452171) (lf 11745452171)) (node (lf 135804250415303) (lf 972868789379727398) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249067201) (lf 8707836057283482812428) (lf 17249067201) (lf 17249067201))) (node (node (lf 44531361898505) (lf 105562780467216) (lf 9445777908613570691140) (lf 44531361898505)) (node (lf 6936804533563976614036) (lf 882790748243132424) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1892581) (lf 1130537660042870852) (lf 1892581) (lf 1892581)) (node (lf 3211577) (lf 8560181044298291658772) (lf 3211577) (lf 3211577))) (node (node (lf 963857191810515078) (lf 116561118724160) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 85221681004558) (lf 12819226783) (lf 12819226783)) (node (lf 1621353596925313064) (lf 7305541231908302716936) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3408255) (lf 101166210285606) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9463472261) (lf 107213658587176) (lf 8560118002699601379364) (lf 9463472261)) (node (lf 127005338443943) (lf 123156577189928) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062962225558880396) (lf 13959913552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896681) (lf 7674737322161552801800) (lf 16577896681) (lf 16577896681))) (node (node (lf 9887652990688889487364) (lf 15034056899) (lf 1098987168514752560) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 139650862661696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106505241) (lf 107762541953072) (lf 48934106505241) (lf 48934106505241)) (node (lf 3482023) (lf 130851414065166) (lf 3482023) (lf 3482023))) (node (node (lf 114358941237388) (lf 123155772538904) (lf 9076843028238220197958) (lf 114358941237388)) (node (lf 12416622761) (lf 1107970729612066824) (lf 12416622761) (lf 12416622761)) (node (lf 7852597349) (lf 1130537660177088582) (lf 7852597349) (lf 7852597349)) (node (lf 3211591) (lf 135249997512726) (lf 3211591) (lf 3211591))) (node (node (lf 119307280507029) (lf 6641602572536254922782) (lf 119307280507029) (lf 119307280507029)) (node (lf 140750441922748) (lf 1071941932995690510) (lf 140750441922748) (lf 140750441922748)) (node (lf 1941613) (lf 9445399573259522048008) (lf 1941613) (lf 1941613)) (node (lf 79169669586960) (lf 16375513136) (lf 79169669586960) (lf 79169669586960)))) (node (node (node (lf 2617368583) (lf 878307491996762156) (lf 9445831934216913190948) (lf 2617368583)) (node (lf 57728185999399) (lf 117659287601196) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101206673) (lf 1130494776941264932) (lf 15101206673) (lf 15101206673)) (node (lf 17248886969) (lf 9002983960264349253640) (lf 17248886969) (lf 17248886969))) (node (node (lf 112710479093893) (lf 684626313029550096) (lf 7305793459875714990136) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 963882483328925760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827027) (lf 135250333057072) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 9445615749340171108366) (lf 3277077) (lf 3277077))) (node (node (lf 117110136283283) (lf 1008905282778464280) (lf 9003074076237361938520) (lf 117110136283283)) (node (lf 1564843) (lf 85221546786828) (lf 1564843) (lf 1564843)) (node (lf 16443547845) (lf 1130538760359821392) (lf 16443547845) (lf 16443547845)) (node (lf 3195235) (lf 1107967979624464406) (lf 3195235) (lf 3195235))) (node (node (lf 1269907) (lf 105563719991326) (lf 1269907) (lf 1269907)) (node (lf 1026937276964839618) (lf 1130512368053829652) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114718383) (lf 114358336749576) (lf 17114718383) (lf 17114718383)) (node (lf 107212584845336) (lf 134153572876356) (lf 107212584845336) (lf 107212584845336))))) (node (node (node (node (lf 286739) (lf 756694358199435294) (lf 135254426697816) (lf 286739)) (node (lf 1368227) (lf 774711499716657192) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 882790749182656534) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986913395) (lf 7969741112153366380552) (lf 7986913395) (lf 7986913395))) (node (node (lf 40134926016521) (lf 1736867) (lf 8560262118987189125158) (lf 40134926016521)) (node (lf 128104447385737) (lf 15033810990) (lf 128104447385737) (lf 128104447385737)) (node (lf 1098995421161226388) (lf 1130538757407031332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445881521099734106334) (lf 7674584201973245181964) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 96217938911367) (lf 918828891647606800) (lf 9445624786226239815748) (lf 96217938911367)) (node (lf 31339638464533) (lf 1130484879457419272) (lf 31339638464533) (lf 31339638464533)) (node (lf 1153045214564909264) (lf 1130512371275055172) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227943) (lf 108861583835156) (lf 3227943) (lf 3227943))) (node (node (lf 87421443301523) (lf 810742501396086828) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058205) (lf 1107970729880502284) (lf 12685058205) (lf 12685058205)) (node (lf 16040911047) (lf 1130534364192292972) (lf 16040911047) (lf 16040911047)) (node (lf 3162487) (lf 9076843001849941131286) (lf 3162487) (lf 3162487)))) (node (node (node (lf 7158066364012550996100) (lf 774711505823563816) (lf 7305658340891777351716) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 11274879016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053954476615417994) (lf 11007123492) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2023543) (lf 7305739390291907379208) (lf 2023543) (lf 2023543))) (node (node (lf 684626317392527492) (lf 123158390112320) (lf 1153022668266995760) (lf 684626317392527492)) (node (lf 26941055082509) (lf 1008911881727377460) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211661586583) (lf 1062940781927301158) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248821441) (lf 7305586271203111387150) (lf 17248821441) (lf 17248821441))) (node (node (lf 44533509398541) (lf 117657408552976) (lf 8560226107782356140102) (lf 44533509398541)) (node (lf 9002857884217955877012) (lf 936833943771676680) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1876131) (lf 1153059506470518852) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 8707836061681529323540) (lf 3375425) (lf 3375425))) (node (node (lf 48929945346069) (lf 14228357192) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 882790748645785614) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 7231763262812585050120) (lf 1908965) (lf 1908965)) (node (lf 3178881) (lf 130853024677926) (lf 3178881) (lf 3178881)))) (node (node (node (lf 10000375941) (lf 963877533915988008) (lf 9445615761434799013924) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 1144037461929738280) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449747471) (lf 15570526312) (lf 7449747471) (lf 7449747471)) (node (lf 17249001689) (lf 9002902895471056437256) (lf 17249001689) (lf 17249001689))) (node (node (lf 95117487743115) (lf 117661972848726) (lf 1107999865461932080) (lf 95117487743115)) (node (lf 61026184060967) (lf 1835080) (lf 61026184060967) (lf 61026184060967)) (node (lf 189121973256216) (lf 114359611818032) (lf 189121973256216) (lf 189121973256216)) (node (lf 3211529) (lf 7969732108252646506510) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 7084306412609045069848) (lf 9445831952908610863174) (lf 1543675923)) (node (lf 12416524441) (lf 698136016963354636) (lf 12416524441) (lf 12416524441)) (node (lf 7315693637) (lf 1153059506604736582) (lf 7315693637) (lf 7315693637)) (node (lf 3457359) (lf 7969732112650693017622) (lf 3457359) (lf 3457359))) (node (node (lf 101715094446217) (lf 9371720695450234617886) (lf 101715094446217) (lf 101715094446217)) (node (lf 565315) (lf 1130485979774369812) (lf 565315) (lf 565315)) (node (lf 130307900154029) (lf 7305586267904576503816) (lf 130307900154029) (lf 130307900154029)) (node (lf 112163273441296) (lf 108863999754296) (lf 112163273441296) (lf 112163273441296)))) (node (node (node (lf 4765048839) (lf 11678277678) (lf 972868784883105830) (lf 4765048839)) (node (lf 57727649128485) (lf 1008911881190506540) (lf 57727649128485) (lf 57727649128485)) (node (lf 14295916691) (lf 1130504672546062372) (lf 14295916691) (lf 14295916691)) (node (lf 1153056760913526968) (lf 9076842994153359736840) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 7527046280383705464964) (lf 6420178585559972954128) (lf 9445615772429915291704) (lf 7527046280383705464964)) (node (lf 35737416622121) (lf 14228750408) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728715) (lf 882806692436803640) (lf 1728715) (lf 1728715)) (node (lf 3326231) (lf 9076689875064563744782) (lf 3326231) (lf 3326231))) (node (node (lf 99516071190661) (lf 15033630744) (lf 9003074085033454960744) (lf 99516071190661)) (node (lf 1466523) (lf 882790748511567884) (lf 1466523) (lf 1466523)) (node (lf 1892455) (lf 1130533263338471512) (lf 1892455) (lf 1892455)) (node (lf 3228009) (lf 7969822184643240591382) (lf 3228009) (lf 3228009))) (node (node (lf 103364630364300) (lf 117658348077086) (lf 103364630364300) (lf 103364630364300)) (node (lf 8412670172895966150788) (lf 1044920335634071572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248936173) (lf 134149546344456) (lf 17248936173) (lf 17248936173)) (node (lf 116559172534296) (lf 118760544075846) (lf 116559172534296) (lf 116559172534296))))) (node (node (node (node (lf 1204357) (lf 10603749406) (lf 134155988795496) (lf 1204357)) (node (lf 29140078370853) (lf 95668786282536) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852101) (lf 936833944711200790) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577880243) (lf 828737101985349640) (lf 16577880243) (lf 16577880243))) (node (node (lf 79791760605864921497911300) (lf 1835075) (lf 8707908129171172032550) (lf 79791760605864921497911300)) (node (lf 1044928033423917192) (lf 1008911881324724270) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48934106488855) (lf 828753601303609382) (lf 48934106488855) (lf 48934106488855)) (node (lf 9408965512754617893054) (lf 972854491231944716) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 783713206245908618) (lf 7084333429808762830864) (lf 8781587035567761784900) (lf 783713206245908618)) (node (lf 101716973740197) (lf 738675560167014408) (lf 101716973740197) (lf 101716973740197)) (node (lf 140752589619408) (lf 1130522266879852612) (lf 140752589619408) (lf 140752589619408)) (node (lf 3391789) (lf 129752305074196) (lf 3391789) (lf 3391789))) (node (node (lf 118207768879239) (lf 95667981189166) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592287) (lf 698140415144149006) (lf 4362592287) (lf 4362592287)) (node (lf 15503777959) (lf 1130537662861443182) (lf 15503777959) (lf 15503777959)) (node (lf 3342711) (lf 108862657576996) (lf 3342711) (lf 3342711)))) (node (node (node (lf 2483101701) (lf 878297596123529256) (lf 9002758795676143108132) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 15033761832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 1269808) (lf 112713566560397) (lf 112713566560397)) (node (lf 1684411689229664342) (lf 7305793433487435923464) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 756688309946753156) (lf 14228414536) (lf 1044942872669356080) (lf 756688309946753156)) (node (lf 90671650296583557193433100) (lf 123157382496308) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 135804116066455) (lf 1098969578946330662) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 91268994875406) (lf 3195139) (lf 3195139))) (node (node (lf 10035389090457605750792) (lf 112159850299408) (lf 9076734941847163109446) (lf 10035389090457605750792)) (node (lf 35737953542169) (lf 1044920334828765192) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892515) (lf 1130522267014070342) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 10066722838) (lf 3522881) (lf 3522881))) (node (node (lf 31337759285257) (lf 139653010391166) (lf 31337759285257) (lf 31337759285257)) (node (lf 96718788228421268288241712) (lf 936833944174329870) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925227) (lf 8559928836122088685576) (lf 1925227) (lf 1925227)) (node (lf 734173610343907344) (lf 12348489776) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 13221666949) (lf 1144006675268616232) (lf 9445624768634053771300) (lf 13221666949)) (node (lf 26940786663461) (lf 918829993038299180) (lf 26940786663461) (lf 26940786663461)) (node (lf 1504262754050555918) (lf 15973179502) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16577667257) (lf 8560226073697495678984) (lf 16577667257) (lf 16577667257))) (node (node (lf 112711552835723) (lf 1144031966183538774) (lf 1071975465952673840) (lf 112711552835723)) (node (lf 131404458746023) (lf 17047322750) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101272279) (lf 127553751547952) (lf 15101272279) (lf 15101272279)) (node (lf 3326217) (lf 828740400520232974) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 1008898685708599320) (lf 8707908152260916215888) (lf 7748434236364146507923)) (node (lf 417835) (lf 698140415009931276) (lf 417835) (lf 417835)) (node (lf 6778560549) (lf 1130531063778312272) (lf 6778560549) (lf 6778560549)) (node (lf 3473751) (lf 828744798566744086) (lf 3473751) (lf 3473751))) (node (node (lf 828746454143238280) (lf 954858789117739038) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663171) (lf 1130493676355878932) (lf 1663171) (lf 1663171)) (node (lf 1067481769849749676) (lf 8707538817509052563464) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 1144003925214478352) (lf 129754720993336) (lf 1144003925214478352) (lf 1144003925214478352)))) (node (node (node (lf 13355786375) (lf 107214061240366) (lf 1153012772662280230) (lf 13355786375)) (node (lf 31339370061833) (lf 116561924161580) (lf 31339370061833) (lf 31339370061833)) (node (lf 8929188018558074372242) (lf 1130512369127571492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153055660596461752) (lf 9445795890026731372552) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1171471) (lf 954849992085061648) (lf 9076689898154307928120) (lf 1171471)) (node (lf 26941055115281) (lf 117661972922454) (lf 26941055115281) (lf 26941055115281)) (node (lf 1663131) (lf 936849887965347896) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 9445669792535699652622) (lf 3408159) (lf 3408159))) (node (node (lf 117108525670533) (lf 112160790511646) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056347) (lf 936833944040112140) (lf 2056347) (lf 2056347)) (node (lf 7047274535) (lf 1130538760896692312) (lf 7047274535) (lf 7047274535)) (node (lf 3195245) (lf 8560172038198548529174) (lf 3195245) (lf 3195245))) (node (node (lf 157234323775510) (lf 7896071241543333707806) (lf 157234323775510) (lf 157234323775510)) (node (lf 127008023044231) (lf 1130534358286712852) (lf 127008023044231) (lf 127008023044231)) (node (lf 17248936145) (lf 738665108900970504) (lf 17248936145) (lf 17248936145)) (node (lf 95668451639342) (lf 134153707094086) (lf 95668451639342) (lf 95668451639342))))) (node (node (node (node (lf 1204359) (lf 112160789782558) (lf 140753327095916) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 7895990182247599030312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166948361) (lf 1044920335768289302) (lf 48933166948361) (lf 48933166948361)) (node (lf 1675403390463279156) (lf 972852292208689160) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 84122371432583) (lf 112163072270400) (lf 882806686598234160) (lf 84122371432583)) (node (lf 3154485291) (lf 1144030865262624814) (lf 3154485291) (lf 3154485291)) (node (lf 119311441748167) (lf 891803996086911014) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105599) (lf 7969876222341210996748) (lf 2105599) (lf 2105599))) (node (node (lf 9346855575561) (lf 7895990169053459496976) (lf 8560262135479863541828) (lf 9346855575561)) (node (lf 101716973625493) (lf 85221278351368) (lf 101716973625493) (lf 101716973625493)) (node (lf 942183) (lf 1130533261996294212) (lf 942183) (lf 942183)) (node (lf 3211569) (lf 1153002877057630228) (lf 3211569) (lf 3211569))) (node (node (lf 7895918115861830975622) (lf 1671324) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341855) (lf 738675560569667598) (lf 8523341855) (lf 8523341855)) (node (lf 1621353597059760168) (lf 1130538762775740532) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3391869) (lf 134151425392676) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630618117) (lf 11274838056) (lf 972867685371478052) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1008911880922071080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 13154607172) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114783959) (lf 8707745983091911983112) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476787339) (lf 14228750499) (lf 936857579513495600) (lf 11476787339)) (node (lf 846771849111306380) (lf 13691781184) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9076770979996205891734) (lf 1153012774474874918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 108861181181966) (lf 3293443) (lf 3293443))) (node (node (lf 114908697043081) (lf 123159530569744) (lf 9002983994349209714758) (lf 114908697043081)) (node (lf 11511056563710483300376) (lf 1071941932593037320) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1990819) (lf 1130533262130511942) (lf 1990819) (lf 1990819)) (node (lf 3260741) (lf 114359276273686) (lf 3260741) (lf 3260741))) (node (node (lf 10330428896601853558792) (lf 7084306415907579953182) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806492703664571351088) (lf 1044920335231418382) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15906726059) (lf 7674512142180183867400) (lf 15906726059) (lf 15906726059)) (node (lf 810737552788455440) (lf 14496235568) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 1543577607) (lf 878297596391964716) (lf 9076770951952484466724) (lf 1543577607)) (node (lf 31339370061863) (lf 810742495758942252) (lf 31339370061863) (lf 31339370061863)) (node (lf 184723389874192) (lf 16846340214) (lf 184723389874192) (lf 184723389874192)) (node (lf 16443580633) (lf 9076734907762302648328) (lf 16443580633) (lf 16443580633))) (node (node (lf 95118293082253) (lf 6346364587667236257808) (lf 1153049056546455600) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 17047486590) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709622493337) (lf 130852286480432) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244303) (lf 7305793436785970806798) (lf 3244303) (lf 3244303))) (node (node (lf 99516071190675) (lf 95667712540696) (lf 8707908156658962727000) (lf 99516071190675)) (node (lf 1548459) (lf 738675560435449868) (lf 1548459) (lf 1548459)) (node (lf 15638241445) (lf 1130534362313244752) (lf 15638241445) (lf 15638241445)) (node (lf 3342681) (lf 972859988790083606) (lf 3342681) (lf 3342681))) (node (node (lf 972878684850667656) (lf 98966650126366) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11953940559313576148996) (lf 1130504671472320532) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114718443) (lf 9127198728) (lf 17114718443) (lf 17114718443)) (node (lf 10939990040) (lf 114362363281476) (lf 10939990040) (lf 10939990040)))) (node (node (node (lf 11208417415) (lf 1144009971319816227) (lf 7969876236634862157862) (lf 11208417415)) (node (lf 101716168335525) (lf 1008923975818592300) (lf 101716168335525) (lf 101716168335525)) (node (lf 117112149942421) (lf 1130531060825522212) (lf 117112149942421) (lf 117112149942421)) (node (lf 8658002029) (lf 675616913140924428) (lf 8658002029) (lf 8658002029))) (node (node (lf 3154370575) (lf 92368640737296) (lf 8781623057767711047736) (lf 3154370575)) (node (lf 11215908654132681310224) (lf 139653010784382) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101321375) (lf 1130531062167699512) (lf 15101321375) (lf 15101321375)) (node (lf 3178789) (lf 9076770939857856561166) (lf 3178789) (lf 3178789))) (node (node (lf 7822230220957885309074) (lf 783718704608559144) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 532541) (lf 1044920335097200652) (lf 532541) (lf 532541)) (node (lf 7986798663) (lf 1071984265065775208) (lf 7986798663) (lf 7986798663)) (node (lf 3342701) (lf 9445624760937472376854) (lf 3342701) (lf 3342701))) (node (node (lf 855771350710796430) (lf 123158993813534) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035945575395639430) (lf 16845553686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17248886993) (lf 8707601867903835865096) (lf 17248886993) (lf 17248886993)) (node (lf 107215269888064) (lf 127557308317776) (lf 107215269888064) (lf 107215269888064)))))) (node (node (node (node (node (lf 155653) (lf 117658213859395) (lf 140751448047696) (lf 155653)) (node (lf 303139) (lf 6641602578033813061672) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 85222217875478) (lf 40136939708425) (lf 40136939708425)) (node (lf 140753462165712) (lf 7231871349203642138632) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 40133852209157) (lf 12886237248) (lf 7969930279830390702118) (lf 40133852209157)) (node (lf 128104447402121) (lf 105564793733166) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098997070630109380) (lf 1098968479434702884) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1720445434923434046) (lf 135249326424076) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 96216999387271) (lf 6420241635954756255760) (lf 8707755023276515573828) (lf 96216999387271)) (node (lf 1089970077883973778) (lf 698136016694919176) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 141302345490649) (lf 1107986673805738040) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326245) (lf 9932505108) (lf 3326245) (lf 3326245))) (node (node (lf 47830836387863) (lf 963862689703706664) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559213) (lf 1130534357749841932) (lf 12953559213) (lf 12953559213)) (node (lf 15638257863) (lf 1130538761970434152) (lf 15638257863) (lf 15638257863)) (node (lf 3277173) (lf 8707836062781040951318) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1597579) (lf 1144003926154002462) (lf 140753998184566) (lf 1597579)) (node (lf 125906229469349) (lf 954862088323760168) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745161) (lf 1130537656955863062) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547829) (lf 1107960283043069960) (lf 16443547829) (lf 16443547829))) (node (node (lf 92919001325701) (lf 116561320345664) (lf 1071957873766367280) (lf 92919001325701)) (node (lf 15772016811) (lf 117659824472116) (lf 15772016811) (lf 15772016811)) (node (lf 119311441649815) (lf 1130522264866586662) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358772929) (lf 9445705820233207054348) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 44533509398543) (lf 9664266256) (lf 9445795923012080205892) (lf 44533509398543)) (node (lf 9002857885867424759972) (lf 1130511267736879112) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1925349) (lf 1107993270875504708) (lf 1925349) (lf 1925349)) (node (lf 3277113) (lf 9445624759837960749076) (lf 3277113) (lf 3277113))) (node (node (lf 1253401) (lf 963875883843240000) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 137998239137806) (lf 17114325167) (lf 17114325167)) (node (lf 1908967) (lf 9445363544462503018504) (lf 1908967) (lf 1908967)) (node (lf 3473791) (lf 108862791794726) (lf 3473791) (lf 3473791)))) (node (node (node (lf 10000343173) (lf 112161461657640) (lf 9445561718239270469668) (lf 10000343173)) (node (lf 127004935774343) (lf 1144006672785145896) (lf 127004935774343) (lf 127004935774343)) (node (lf 1062963875027648652) (lf 16846028880) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577896665) (lf 7969885227341442498568) (lf 16577896665) (lf 16577896665))) (node (node (lf 9887652990688889487364) (lf 139651668271230) (lf 1107994367903711280) (lf 9887652990688889487364)) (node (lf 1062952877763625100) (lf 1671240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 189121973370952) (lf 138001863180336) (lf 189121973370952) (lf 189121973370952)) (node (lf 3514795) (lf 135249460641806) (lf 3514795) (lf 3514795))) (node (node (lf 114358941237384) (lf 6420178589958019465240) (lf 9445777909713082318918) (lf 114358941237384)) (node (lf 12416622745) (lf 1130538755527983112) (lf 12416622745) (lf 12416622745)) (node (lf 7047258181) (lf 1107994370387132486) (lf 7047258181) (lf 7047258181)) (node (lf 3260743) (lf 140747555733526) (lf 3260743) (lf 3260743))) (node (node (lf 101715094462601) (lf 7084324430306089467934) (lf 101715094462601) (lf 101715094462601)) (node (lf 140750441922744) (lf 1130534357884059662) (lf 140750441922744) (lf 140750441922744)) (node (lf 1639370194860933164) (lf 82472499068936) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 107212047974416) (lf 16509747248) (lf 107212047974416) (lf 107212047974416)))) (node (node (node (lf 4764852231) (lf 94568939323436) (lf 828753594659766310) (lf 4764852231)) (node (lf 57727112241161) (lf 15033794604) (lf 57727112241161) (lf 57727112241161)) (node (lf 123159329734800) (lf 90170355744804) (lf 123159329734800) (lf 123159329734800)) (node (lf 17248755897) (lf 9076770936559321677832) (lf 17248755897) (lf 17248755897))) (node (node (lf 112711552966797) (lf 774704907478728720) (lf 7674728341350577111096) (lf 112711552966797)) (node (lf 26941189365801) (lf 123158994092096) (lf 26941189365801) (lf 26941189365801)) (node (lf 1827019) (lf 138005219033136) (lf 1827019) (lf 1827019)) (node (lf 3326229) (lf 7674737325460087685134) (lf 3326229) (lf 3326229))) (node (node (lf 86321931657349) (lf 105563317338136) (lf 9445795934007196483672) (lf 86321931657349)) (node (lf 1564827) (lf 137998104920076) (lf 1564827) (lf 1564827)) (node (lf 16443547813) (lf 1153059507275825232) (lf 16443547813) (lf 16443547813)) (node (lf 3342691) (lf 1153003976569258006) (lf 3342691) (lf 3342691))) (node (node (lf 1269899) (lf 10603790366) (lf 1269899) (lf 1269899)) (node (lf 954875284410613892) (lf 936833944576983060) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140203773452463) (lf 118756383326216) (lf 140203773452463) (lf 140203773452463)) (node (lf 112161126023192) (lf 135253084520516) (lf 112161126023192) (lf 112161126023192))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774708756708950046) (lf 140751984918616) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 918828893258219560) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 1130511268676403222) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577896691) (lf 8560036922513145774088) (lf 16577896691) (lf 16577896691))) (node (node (lf 40134926082057) (lf 1736771) (lf 8707836071577133973542) (lf 40134926082057)) (node (lf 128105521160329) (lf 139649654702126) (lf 128105521160329) (lf 128105521160329)) (node (lf 1098997070629994644) (lf 1153011674963247140) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 9445881521099734106302) (lf 747674507178983436) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6420178585566483398790) (lf 954857688666570768) (lf 7969930296323065118788) (lf 6420178585566483398790)) (node (lf 64325255864357) (lf 698140414741495816) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709958062288) (lf 936856485035114564) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260711) (lf 114359142055956) (lf 3260711) (lf 3260711))) (node (node (lf 118207768879251) (lf 94568469561388) (lf 118207768879251) (lf 118207768879251)) (node (lf 12684992669) (lf 1130538755796418572) (lf 12684992669) (lf 12684992669)) (node (lf 16040911015) (lf 1099008061853302892) (lf 16040911015) (lf 16040911015)) (node (lf 3211639) (lf 91270471270436) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1089541) (lf 878296496611885096) (lf 7969741127546529169444) (lf 1089541)) (node (lf 8412526040113757855906) (lf 13691584552) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912724082885) (lf 16845668388) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826975260759) (lf 7674674271766769500168) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 756683911430455428) (lf 13691543624) (lf 891820483057057840) (lf 756683911430455428)) (node (lf 59926672416805) (lf 9371810779537410097204) (lf 59926672416805) (lf 59926672416805)) (node (lf 135804116164759) (lf 1130533259983028262) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248821441) (lf 7969669057857863204878) (lf 17248821441) (lf 17248821441))) (node (node (lf 44533509398537) (lf 15033565200) (lf 8707800060372300988486) (lf 44533509398537)) (node (lf 9002857885867424645268) (lf 1130517864806744072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1925351) (lf 936857584546742342) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 9445705824631253565460) (lf 3408193) (lf 3408193))) (node (node (lf 31337759301641) (lf 15033663560) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738356228145) (lf 1130511268139532302) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241449) (lf 7305550239107557474312) (lf 15638241449) (lf 15638241449)) (node (lf 734170311808974864) (lf 134151559610406) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 11074117765) (lf 123156576927779) (lf 7969885242734605287460) (lf 11074117765)) (node (lf 1035920284480454790) (lf 6641611587432091074604) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7449665551) (lf 16846225512) (lf 7449665551) (lf 7449665551)) (node (lf 17249001657) (lf 9076689871766028861448) (lf 17249001657) (lf 17249001657))) (node (node (lf 112709673787531) (lf 15034122435) (lf 1153035862406725680) (lf 112709673787531)) (node (lf 61026184060943) (lf 17046683720) (lf 61026184060943) (lf 61026184060943)) (node (lf 123709622509781) (lf 138002668585008) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227913) (lf 747675606690611214) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 756688305114120216) (lf 8560262142076933308496) (lf 10134659219)) (node (lf 864792845361676440) (lf 1130481581190922252) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 7315693605) (lf 972891879123910736) (lf 7315693605) (lf 7315693605)) (node (lf 3490127) (lf 8560027923010472411158) (lf 3490127) (lf 3490127))) (node (node (lf 119307280490633) (lf 95668115193886) (lf 119307280490633) (lf 119307280490633)) (node (lf 581699) (lf 10403086356) (lf 581699) (lf 581699)) (node (lf 15906676941) (lf 7674521149379438624776) (lf 15906676941) (lf 15906676941)) (node (lf 116559172468752) (lf 114361557975096) (lf 116559172468752) (lf 116559172468752)))) (node (node (node (lf 9597689991) (lf 864786796906020910) (lf 1044926379994775590) (lf 9597689991)) (node (lf 31338833158153) (lf 9371810775139363586092) (lf 31338833158153) (lf 31338833158153)) (node (lf 16309215443) (lf 882795697320525860) (lf 16309215443) (lf 16309215443)) (node (lf 1153056760913395896) (lf 9445777875628221857800) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 7527046286980976582794) (lf 86871082516496) (lf 7674737348549831868472) (lf 7527046286980976582794)) (node (lf 26941189333009) (lf 117661971955784) (lf 26941189333009) (lf 26941189333009)) (node (lf 2056403) (lf 1130511270958104632) (lf 2056403) (lf 2056403)) (node (lf 3375385) (lf 9445624756539425865742) (lf 3375385) (lf 3375385))) (node (node (lf 117108257235077) (lf 139648178307096) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056371) (lf 1130511268005314572) (lf 2056371) (lf 2056371)) (node (lf 7449944167) (lf 1071975468972752984) (lf 7449944167) (lf 7449944167)) (node (lf 3260777) (lf 9076626829067826954262) (lf 3260777) (lf 3260777))) (node (node (lf 846763051944411276) (lf 15033679902) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 1130531059751780372) (lf 1630279) (lf 1630279)) (node (lf 16040960209) (lf 135249057988616) (lf 16040960209) (lf 16040960209)) (node (lf 116558433640472) (lf 127556637229126) (lf 116558433640472) (lf 116558433640472))))) (node (node (node (node (lf 1335429) (lf 878307491057238046) (lf 135255500439656) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 7084333443002902364200) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874309) (lf 1130517865746268182) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224480056519836713138) (lf 882780298319101960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79791760605869319544422404) (lf 1835203) (lf 9445777892120896274470) (lf 79791760605869319544422404)) (node (lf 8560118005452542083208) (lf 9371810776238875213870) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 65426915254295) (lf 1130504672680280102) (lf 65426915254295) (lf 65426915254295)) (node (lf 2105473) (lf 1107962482066325516) (lf 2105473) (lf 2105473))) (node (node (lf 783713206245908614) (lf 783705504831881232) (lf 9002947964452679057476) (lf 783713206245908614)) (node (lf 101716973740181) (lf 1130493675550572552) (lf 101716973740181) (lf 101716973740181)) (node (lf 843877) (lf 1044942876092203076) (lf 843877) (lf 843877)) (node (lf 3457327) (lf 135249863294996) (lf 3457327) (lf 3457327))) (node (node (lf 118208171532435) (lf 112161864253486) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523358271) (lf 1130485979371716622) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 1108016360619688046) (lf 1908841) (lf 1908841)) (node (lf 3449251) (lf 114360215797796) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 810740302842593320) (lf 9445480653445977653284) (lf 4630585349)) (node (lf 1368103) (lf 864783492264230952) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 2056240) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114783987) (lf 7674728314962298044424) (lf 17114783987) (lf 17114783987))) (node (node (lf 1006739467) (lf 14228676680) (lf 1098986069003108400) (lf 1006739467)) (node (lf 95119232770189) (lf 123159530864692) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061571270) (lf 1130537658029604902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 9529851918) (lf 3219847) (lf 3219847))) (node (node (lf 79724190736521) (lf 116557896810512) (lf 9445669823322025230406) (lf 79724190736521)) (node (lf 31339638497305) (lf 1130531058946473992) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990891) (lf 1044943975603830854) (lf 1990891) (lf 1990891)) (node (lf 3178821) (lf 101165136543766) (lf 3178821) (lf 3178821))) (node (node (lf 48929945329673) (lf 6346436652957855711262) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705601592) (lf 1130517865209397262) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449976939) (lf 9445372551661757775880) (lf 7449976939) (lf 7449976939)) (node (lf 711647910458277904) (lf 13153894448) (lf 711647910458277904) (lf 711647910458277904)))) (node (node (node (lf 13221798021) (lf 1144021519011135528) (lf 8560262117887677497380) (lf 13221798021)) (node (lf 31338833174565) (lf 7895990184446622285868) (lf 31338833174565) (lf 31338833174565)) (node (lf 183625824387086) (lf 16846274670) (lf 183625824387086) (lf 183625824387086)) (node (lf 17248985321) (lf 8707800026287440527368) (lf 17248985321) (lf 17248985321))) (node (node (lf 86321394720901) (lf 139653010448510) (lf 1108004263508508720) (lf 86321394720901)) (node (lf 131403384938639) (lf 1835220) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709622509721) (lf 138004279394352) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195149) (lf 972855590743572494) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 94568200896536) (lf 9445777915210640457808) (lf 1220629)) (node (lf 1414164371881738282) (lf 1130485979237498892) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15906709733) (lf 1062963871671484496) (lf 15906709733) (lf 15906709733)) (node (lf 3178841) (lf 882787994900496406) (lf 3178841) (lf 3178841))) (node (node (lf 972861642219094152) (lf 7895990176750040891422) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1728707) (lf 747682760227078164) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 9445408580458776805384) (lf 1957999) (lf 1957999)) (node (lf 85772108062744) (lf 135252279214136) (lf 85772108062744) (lf 85772108062744)))) (node (node (node (lf 10134610055) (lf 112161864310830) (lf 7231952430489609371686) (lf 10134610055)) (node (lf 57728186064937) (lf 123158993928236) (lf 57728186064937) (lf 57728186064937)) (node (lf 119311307530437) (lf 972867689868099620) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089211) (lf 9445804897225986129928) (lf 2089211) (lf 2089211))) (node (node (lf 25840603766799) (lf 6346436645261274316816) (lf 7969930289725995352120) (lf 25840603766799)) (node (lf 35737416605713) (lf 15034122444) (lf 35737416605713) (lf 35737416605713)) (node (lf 1126021966727823514) (lf 1130517868027969592) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3440927) (lf 8560262105793049591822) (lf 3440927) (lf 3440927))) (node (node (lf 117110136348821) (lf 963857192145567774) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224227824150015983770) (lf 1130517865075179532) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7986864231) (lf 1153059507812696152) (lf 7986864231) (lf 7986864231)) (node (lf 3244397) (lf 7674737329858134196246) (lf 3244397) (lf 3244397))) (node (node (lf 157234323775502) (lf 1008911880250982430) (lf 157234323775502) (lf 157234323775502)) (node (lf 126458200121538) (lf 1130537656821645332) (lf 126458200121538) (lf 126458200121538)) (node (lf 17248919785) (lf 6789140484234552836104) (lf 17248919785) (lf 17248919785)) (node (lf 107214061928494) (lf 135253218738246) (lf 107214061928494) (lf 107214061928494))))) (node (node (node (node (lf 1335431) (lf 116559172583454) (lf 135255903092846) (lf 1335431)) (node (lf 99517413531813) (lf 1008901985317273640) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 1130531059885998102) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662549) (lf 1044909887320358920) (lf 16443662549) (lf 16443662549))) (node (node (lf 92918464454791) (lf 112163071483968) (lf 891813885987192880) (lf 92918464454791)) (node (lf 11745468587) (lf 1008923975952810030) (lf 11745468587) (lf 11745468587)) (node (lf 119311441748119) (lf 1130512369261789222) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249067233) (lf 7969885229540465754124) (lf 17249067233) (lf 17249067233))) (node (node (lf 26939175854093) (lf 1008901983706660880) (lf 8707836088069808390212) (lf 26939175854093)) (node (lf 134702591025317) (lf 137997836484616) (lf 134702591025317) (lf 134702591025317)) (node (lf 942187) (lf 1071964473856475204) (lf 942187) (lf 942187)) (node (lf 3244337) (lf 7674674278363839266836) (lf 3244337) (lf 3244337))) (node (node (lf 963857191877664914) (lf 14362574934) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12953575599) (lf 1130493675953225742) (lf 12953575599) (lf 12953575599)) (node (lf 13282128667113555558440) (lf 76974940848136) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3416479) (lf 135250937036836) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 864783498371137576) (lf 1044925280483147812) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 112161460912168) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062963875027697860) (lf 16845930564) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577781975) (lf 9002893888271801679880) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624270987) (lf 14228750403) (lf 972886377069330480) (lf 13624270987)) (node (lf 1062952877763674276) (lf 14228652096) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9076798002144061472918) (lf 1153059504457252902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 114358739402766) (lf 3318163) (lf 3318163))) (node (node (lf 79724123619464) (lf 1144030863249358864) (lf 9445705852119044259910) (lf 79724123619464)) (node (lf 106115288703145) (lf 1130534357481406472) (lf 106115288703145) (lf 106115288703145)) (node (lf 8929278100447367282850) (lf 1071965573368102982) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 118757322850326) (lf 3293509) (lf 3293509))) (node (node (lf 10330573028832560988168) (lf 756691603649003550) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115624304824) (lf 1130531059349127182) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040943819) (lf 7969660047360073564168) (lf 16040943819) (lf 16040943819)) (node (lf 10939924496) (lf 15570108464) (lf 10939924496) (lf 10939924496)))) (node (node (node (lf 2617319431) (lf 810742501865848876) (lf 9445705833427346587684) (lf 2617319431)) (node (lf 26940786663433) (lf 954862088592195628) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101206733) (lf 17181139072) (lf 15101206733) (lf 15101206733)) (node (lf 16443580601) (lf 9445669789237164769288) (lf 16443580601) (lf 16443580601))) (node (node (lf 112710479126669) (lf 6420151563962208682000) (lf 1153052355081388080) (lf 112710479126669)) (node (lf 1071952929991475342) (lf 963875879145504832) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564368537) (lf 138004682096688) (lf 14564368537) (lf 14564368537)) (node (lf 3457297) (lf 7674728318260832927758) (lf 3457297) (lf 3457297))) (node (node (lf 117108257235091) (lf 1008901984243531800) (lf 9076843038133824847960) (lf 117108257235091)) (node (lf 1548443) (lf 1130493675819008012) (lf 1548443) (lf 1548443)) (node (lf 16443613413) (lf 1098992668690514000) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 1044917583901753366) (lf 3318163) (lf 3318163))) (node (node (lf 972878684850651272) (lf 918833290633707550) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11953940559313576148996) (lf 882790749048438804) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943791) (lf 101164197019656) (lf 16040943791) (lf 16040943791)) (node (lf 864780748853870616) (lf 118760409858116) (lf 864780748853870616) (lf 864780748853870616)))) (node (node (node (lf 13355901063) (lf 1144009971319988270) (lf 9445615762534310641702) (lf 13355901063)) (node (lf 92919941079177) (lf 1144037462198173740) (lf 92919941079177) (lf 92919941079177)) (node (lf 134704738771141) (lf 1062939682415673380) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711438234930479164) (lf 7969669056758351577100) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 81604190059559036492267526) (lf 7084306408210998558736) (lf 9076770962947600744504) (lf 81604190059559036492267526)) (node (lf 11215908654132547092496) (lf 139653010849918) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 17114587351) (lf 1130533261190987832) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 9445705821332718682126) (lf 3195173) (lf 3195173))) (node (node (lf 7822230218758660702340) (lf 11275567144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074925) (lf 1130531059214909452) (lf 4094074925) (lf 4094074925)) (node (lf 7986798631) (lf 1130534363923857512) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 8560226081394077073430) (lf 3285391) (lf 3285391))) (node (node (lf 999886538786652302) (lf 123159530684446) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1035945575395639430) (lf 738675561106538518) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153052362330144976) (lf 9002749773083725561864) (lf 1153052362330144976) (lf 1153052362330144976)) (node (lf 13087506504) (lf 129756331606096) (lf 13087506504) (lf 13087506504)))))) (node (node (node (node (node (lf 90119) (lf 139648446742595) (lf 127557845188696) (lf 90119)) (node (lf 319523) (lf 94569274638376) (lf 319523) (lf 319523)) (node (lf 48933703852103) (lf 137998776008726) (lf 48933703852103) (lf 48933703852103)) (node (lf 140753327947984) (lf 7305658325498614562824) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 22541666230281) (lf 1597512) (lf 8707800042780114944038) (lf 22541666230281)) (node (lf 101716168319113) (lf 11677532206) (lf 101716168319113) (lf 101716168319113)) (node (lf 972894631594852500) (lf 1130537657895387172) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204310388959) (lf 140746884644876) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 96217938927759) (lf 7084324422609508073488) (lf 9002902928456405270596) (lf 96217938927759)) (node (lf 1482805) (lf 1130481580922486792) (lf 1482805) (lf 1482805)) (node (lf 141302345490641) (lf 1130538758749208632) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162407) (lf 101165002326036) (lf 3162407) (lf 3162407))) (node (node (lf 47830836371475) (lf 123156577878056) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559197) (lf 1098963530625744908) (lf 12953559197) (lf 12953559197)) (node (lf 15638257831) (lf 1153059508886437992) (lf 15638257831) (lf 15638257831)) (node (lf 3309941) (lf 9445705825730765193238) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1335443) (lf 1144001175226966046) (lf 747687701318516772) (lf 1335443)) (node (lf 99517413499013) (lf 1008905283852206120) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772262603) (lf 1130538756467507222) (lf 15772262603) (lf 15772262603)) (node (lf 16443416757) (lf 1152996279987863560) (lf 16443416757) (lf 16443416757))) (node (node (lf 92919001391241) (lf 963877535526600768) (lf 1098979471933243440) (lf 92919001391241)) (node (lf 8633859947400709554314) (lf 15033860148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804250415255) (lf 1044926383417786406) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105569) (lf 8707908114877520871436) (lf 2105569) (lf 2105569))) (node (node (lf 26939175837705) (lf 13691387920) (lf 9445804930211334963268) (lf 26939175837705)) (node (lf 9002857885867424759956) (lf 891797947497889800) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1990885) (lf 1130538759554515012) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 8560226080294565445652) (lf 3391803) (lf 3391803))) (node (node (lf 13745439023113) (lf 123158188490816) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 828747553117241358) (lf 17114325151) (lf 17114325151)) (node (lf 15638257833) (lf 78074452492296) (lf 15638257833) (lf 15638257833)) (node (lf 3506559) (lf 114360350015526) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11074084997) (lf 112163273637928) (lf 7305793448880598712356) (lf 11074084997)) (node (lf 783718705347707014) (lf 123159530766376) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7449747527) (lf 14496784472) (lf 7449747527) (lf 7449747527)) (node (lf 16577896633) (lf 8560181037701221892104) (lf 16577896633) (lf 16577896633))) (node (node (lf 1206988890464952324) (lf 139651668533374) (lf 1153030364848504880) (lf 1206988890464952324)) (node (lf 1433647) (lf 1736776) (lf 1433647) (lf 1433647)) (node (lf 189121973370904) (lf 108862053597232) (lf 189121973370904) (lf 189121973370904)) (node (lf 3547567) (lf 140747018862606) (lf 3547567) (lf 3547567))) (node (node (lf 114358941221000) (lf 86871619387416) (lf 9445795924111591833670) (lf 114358941221000)) (node (lf 12953526441) (lf 1153006725885853704) (lf 12953526441) (lf 12953526441)) (node (lf 7047258149) (lf 1130538759688732742) (lf 7047258149) (lf 7047258149)) (node (lf 3293511) (lf 738672805482364950) (lf 3293511) (lf 3293511))) (node (node (lf 119307280507017) (lf 774706002158518302) (lf 119307280507017) (lf 119307280507017)) (node (lf 140750441906360) (lf 1130538755930636302) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906726093) (lf 675614714117668872) (lf 15906726093) (lf 15906726093)) (node (lf 112161125957648) (lf 17180917808) (lf 112161125957648) (lf 112161125957648)))) (node (node (node (lf 2617434119) (lf 112161730093100) (lf 882796790993518630) (lf 2617434119)) (node (lf 31339370061861) (lf 918839888643096620) (lf 31339370061861) (lf 31339370061861)) (node (lf 14430150867) (lf 137999715532836) (lf 14430150867) (lf 14430150867)) (node (lf 15638143161) (lf 9445705818034183798792) (lf 15638143161) (lf 15638143161))) (node (node (lf 6346382602072256233604) (lf 6198817656675055681552) (lf 7969876246530466807864) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 123159530963008) (lf 35737416622125) (lf 35737416622125)) (node (lf 2056415) (lf 140747891277872) (lf 2056415) (lf 2056415)) (node (lf 3162391) (lf 7969885230639977381902) (lf 3162391) (lf 3162391))) (node (node (lf 99516339658901) (lf 13691453464) (lf 9445804941206451241048) (lf 99516339658901)) (node (lf 2056383) (lf 828747552983023628) (lf 2056383) (lf 2056383)) (node (lf 15369543845) (lf 1044953871208480856) (lf 15369543845) (lf 15369543845)) (node (lf 3178857) (lf 7305739397988488773654) (lf 3178857) (lf 3178857))) (node (node (lf 86321998758028) (lf 13691502622) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026932878448541828) (lf 1130517865612050452) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1144045712696983726) (lf 127552476479496) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 112160387129368) (lf 140750642741316) (lf 112160387129368) (lf 112160387129368))))) (node (node (node (node (lf 1106053) (lf 783715955963707422) (lf 129757942218856) (lf 1106053)) (node (lf 1466531) (lf 7895981175048344272936) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 891797948437413910) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443662547) (lf 8707610875103090622472) (lf 16443662547) (lf 16443662547))) (node (node (lf 79790579942186610048679940) (lf 14362632278) (lf 8781623047872106397734) (lf 79790579942186610048679940)) (node (lf 828755251310133384) (lf 918839888777314350) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1761367) (lf 91269867372582) (lf 1761367) (lf 1761367)) (node (lf 9445881521099733975230) (lf 828739301008605196) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 711647915559436422) (lf 1008900884195016720) (lf 8560226106682844512324) (lf 711647915559436422)) (node (lf 64325255864341) (lf 10402988040) (lf 64325255864341) (lf 64325255864341)) (node (lf 140752589668568) (lf 1130517868833275972) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309863) (lf 118757188632596) (lf 3309863) (lf 3309863))) (node (node (lf 87421443301511) (lf 112161730035756) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564735) (lf 698139315632504846) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 1130537662727225452) (lf 16577781959) (lf 16577781959)) (node (lf 3252619) (lf 11006246948) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 783718705078321192) (lf 8560036937906308562980) (lf 872488965)) (node (lf 8412490009117514285188) (lf 14228455464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724082829) (lf 11141341222) (lf 114912724082829) (lf 114912724082829)) (node (lf 13798732086116386390102) (lf 7969822176946659196936) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 756688309476966532) (lf 13690798147) (lf 936856480001851440) (lf 756688309476966532)) (node (lf 59926672416781) (lf 116560312729652) (lf 59926672416781) (lf 59926672416781)) (node (lf 135804653068487) (lf 1071947981182058534) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162371) (lf 9076473702282449567758) (lf 3162371) (lf 3162371))) (node (node (lf 10035389073414974177288) (lf 139647641436176) (lf 8781587036667273412678) (lf 10035389073414974177288)) (node (lf 1515577) (lf 972862740790706184) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 1130517868967493702) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 8707908119275567382548) (lf 3440961) (lf 3440961))) (node (node (lf 48929945346057) (lf 14228750492) (lf 48929945346057) (lf 48929945346057)) (node (lf 70922862534705) (lf 891797947900542990) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638241449) (lf 7674485120582419595272) (lf 15638241449) (lf 15638241449)) (node (lf 878285499884830736) (lf 135251071254566) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 13221601413) (lf 123156577935400) (lf 8560181053094384680996) (lf 13221601413)) (node (lf 1035923583015338118) (lf 7084333445201925619756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 183623811121166) (lf 15838961772) (lf 183623811121166) (lf 183623811121166)) (node (lf 16577798361) (lf 9445624753240890982408) (lf 16577798361) (lf 16577798361))) (node (node (lf 95118293049483) (lf 139652204838979) (lf 1044953867785797680) (lf 95118293049483)) (node (lf 61026049777679) (lf 14362968150) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564384981) (lf 118757658394672) (lf 14564384981) (lf 14564384981)) (node (lf 3260681) (lf 7969741115451901263886) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 954855490180153368) (lf 8707836094666878156880) (lf 14161191059)) (node (lf 516157) (lf 698139315498287116) (lf 516157) (lf 516157)) (node (lf 7852564549) (lf 1130522267685158992) (lf 7852564549) (lf 7852564549)) (node (lf 3244369) (lf 9076536757075279380502) (lf 3244369) (lf 3244369))) (node (node (lf 119309428007061) (lf 7084333437505344225310) (lf 119309428007061) (lf 119309428007061)) (node (lf 1614019) (lf 16845537300) (lf 1614019) (lf 1614019)) (node (lf 15906676909) (lf 7969669054559328321544) (lf 15906676909) (lf 15906676909)) (node (lf 963859940119330832) (lf 118759604551736) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 10134560903) (lf 878307492130979886) (lf 1062940778772693030) (lf 10134560903)) (node (lf 57728185999397) (lf 112161729347628) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430134419) (lf 1130511269615927332) (lf 14430134419) (lf 14430134419)) (node (lf 1108019664322756792) (lf 8781713103371979554824) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7527046286980775231620) (lf 7084261372214724771856) (lf 7969885253729721565240) (lf 7527046286980775231620)) (node (lf 35737416622097) (lf 123159664312392) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728667) (lf 891813891691561016) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 7969930266636251168782) (lf 3424537) (lf 3424537))) (node (node (lf 117110136316053) (lf 1008911879848329240) (lf 117110136316053) (lf 117110136316053)) (node (lf 1400987) (lf 891797947766325260) (lf 1400987) (lf 1400987)) (node (lf 7986815079) (lf 1130534362850115672) (lf 7986815079) (lf 7986815079)) (node (lf 3309929) (lf 7305793441184017317910) (lf 3309929) (lf 3309929))) (node (node (lf 1302559) (lf 139648580960286) (lf 1302559) (lf 1302559)) (node (lf 5839069255) (lf 1130533258775068692) (lf 5839069255) (lf 5839069255)) (node (lf 17248936169) (lf 140746616209416) (lf 17248936169) (lf 17248936169)) (node (lf 1143997876692082712) (lf 129755660517446) (lf 1143997876692082712) (lf 1143997876692082712))))) (node (node (node (node (lf 1597573) (lf 107212987498526) (lf 140753058660456) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 783718698971414568) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535120437257) (lf 972862741730230294) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007157) (lf 891787497708060680) (lf 2007157) (lf 2007157))) (node (node (lf 79791760605869320014209030) (lf 105564055601216) (lf 9445804913718660546598) (lf 79791760605869320014209030)) (node (lf 1044936279962468488) (lf 116559910076462) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 65426780905495) (lf 882796796832153638) (lf 65426780905495) (lf 65426780905495)) (node (lf 8658083905) (lf 7674674273965792755724) (lf 8658083905) (lf 8658083905))) (node (node (lf 783713206178758790) (lf 918829991159250960) (lf 9076734940747651481668) (lf 783713206178758790)) (node (lf 103916265447589) (lf 747682759421771784) (lf 103916265447589) (lf 103916265447589)) (node (lf 827427) (lf 1130531062973005892) (lf 827427) (lf 827427)) (node (lf 3506479) (lf 828743699055116308) (lf 3506479) (lf 3506479))) (node (node (lf 118208171532423) (lf 123156980531246) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 10403037198) (lf 4228243487) (lf 4228243487)) (node (lf 57731139051561) (lf 1130538762373087342) (lf 57731139051561) (lf 57731139051561)) (node (lf 3187075) (lf 118758262374436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 11274616867) (lf 828752495148138532) (lf 1409392645)) (node (lf 10846892702916925472774) (lf 918839888374661160) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912724033677) (lf 12349300792) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880279) (lf 7969876220142187741192) (lf 16577880279) (lf 16577880279))) (node (node (lf 9597722763) (lf 139646433034307) (lf 1107993268392067120) (lf 9597722763)) (node (lf 130303739125925) (lf 1008923976355463220) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191327264458147414166) (lf 1107976778201088038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 101164599672846) (lf 3260675) (lf 3260675))) (node (node (lf 114908697059469) (lf 963849490866438160) (lf 8560262136579375169606) (lf 114908697059469)) (node (lf 35737953443865) (lf 1062934733338279944) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925315) (lf 1130531063107223622) (lf 1925315) (lf 1925315)) (node (lf 3195205) (lf 107762206408726) (lf 3195205) (lf 3195205))) (node (node (lf 48932092846101) (lf 6420223629252828135454) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806492703664705601584) (lf 972862741193359374) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16040960235) (lf 81372987424776) (lf 16040960235) (lf 16040960235)) (node (lf 774698305241579536) (lf 13288128560) (lf 774698305241579536) (lf 774698305241579536)))) (node (node (node (lf 1105927) (lf 783720904101576748) (lf 8707836070477622345764) (lf 1105927)) (node (lf 22542605918217) (lf 1008901985585709100) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 16846323828) (lf 1712209) (lf 1712209)) (node (lf 17248985305) (lf 8781587002582412951560) (lf 17248985305) (lf 17248985305))) (node (node (lf 95117487743109) (lf 5829855753602429288464) (lf 1153040260453302320) (lf 95117487743109)) (node (lf 131404458745999) (lf 15034138710) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564384921) (lf 129752774836272) (lf 14564384921) (lf 14564384921)) (node (lf 3244301) (lf 1062927584633159694) (lf 3244301) (lf 3244301))) (node (node (lf 10182836929063844724740) (lf 7084324427007554584600) (lf 9445804936808404729936) (lf 10182836929063844724740)) (node (lf 1564861) (lf 10403020812) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 1130533262801600592) (lf 16443580645) (lf 16443580645)) (node (lf 3211609) (lf 891795194289455126) (lf 3211609) (lf 3211609))) (node (node (lf 972878684850667668) (lf 1008901984646184990) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1613893) (lf 1130494775867523092) (lf 1613893) (lf 1613893)) (node (lf 8523735147) (lf 90169080578056) (lf 8523735147) (lf 8523735147)) (node (lf 878288798956634136) (lf 140749837434936) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 11208351879) (lf 112163273687086) (lf 8560118003799113007142) (lf 11208351879)) (node (lf 57727649128457) (lf 1144026467081895980) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311307530389) (lf 1130522264732368932) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056435) (lf 9445831918823750402056) (lf 2056435) (lf 2056435))) (node (node (lf 2080514063) (lf 6420223621556246741008) (lf 8560226100085774745656) (lf 2080514063)) (node (lf 35737416572945) (lf 139652205478014) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101321431) (lf 972878684984377400) (lf 15101321431) (lf 15101321431)) (node (lf 3473695) (lf 8707836058382994440206) (lf 3473695) (lf 3473695))) (node (node (lf 6641530511650192507012) (lf 123155906789406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362575925) (lf 972862741059141644) (lf 4362575925) (lf 4362575925)) (node (lf 7449927751) (lf 1062977065811017832) (lf 7449927751) (lf 7449927751)) (node (lf 3260781) (lf 7969885235038023893014) (lf 3260781) (lf 3260781))) (node (node (lf 105014031999119) (lf 963857187447832606) (lf 105014031999119) (lf 105014031999119)) (node (lf 117661100425350) (lf 1130538756333289492) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906709713) (lf 7305649318299359805448) (lf 15906709713) (lf 15906709713)) (node (lf 1335452) (lf 140750776959046) (lf 1335452) (lf 1335452))))) (node (node (node (node (lf 1597575) (lf 116558836293662) (lf 140753461313646) (lf 1597575)) (node (lf 95119098552453) (lf 98967321215016) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333810761) (lf 1130533258909286422) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443662517) (lf 1062924286098276360) (lf 16443662517) (lf 16443662517))) (node (node (lf 92919001325703) (lf 112163273834560) (lf 936849882931986480) (lf 92919001325703)) (node (lf 11611234443) (lf 1144037462332391470) (lf 11611234443) (lf 11611234443)) (node (lf 122610110881991) (lf 936839992360697894) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249067201) (lf 9445624755439914237964) (lf 17249067201) (lf 17249067201))) (node (node (lf 44531361898509) (lf 98965710602256) (lf 9445705851019532632132) (lf 44531361898509)) (node (lf 134702591025301) (lf 828747552714588168) (lf 134702591025301) (lf 134702591025301)) (node (lf 942115) (lf 1130534361507938372) (lf 942115) (lf 942115)) (node (lf 3309873) (lf 7674737328758622568468) (lf 3309873) (lf 3309873))) (node (node (lf 963853893275631750) (lf 1835164) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953575583) (lf 747682759824424974) (lf 12953575583) (lf 12953575583)) (node (lf 13282128667113555558440) (lf 630578717843881992) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359103) (lf 140748495257636) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630683653) (lf 878307491728326696) (lf 1098968476816900132) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 116559507423272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 936861435992506508) (lf 13288824902) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1144050111280365782) (lf 9076680864566774104072) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7453250302387237781643) (lf 117661435084867) (lf 1044943972181000240) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 117660629778496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798001593970114710) (lf 101165472088112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 118756785979406) (lf 3350935) (lf 3350935))) (node (node (lf 936828446616682632) (lf 864776900563173400) (lf 8707908146763358076998) (lf 936828446616682632)) (node (lf 106115288703129) (lf 1098963530357309448) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876069) (lf 1130534361642156102) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 127553416003606) (lf 3342661) (lf 3342661))) (node (node (lf 84122774184073) (lf 1008898686111252510) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151800) (lf 1062934733740933134) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 8559955857719852957704) (lf 16040943787) (lf 16040943787)) (node (lf 864780748316999696) (lf 15838576688) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 4764803079) (lf 11544059948) (lf 8707908128071660404772) (lf 4764803079)) (node (lf 57727649128487) (lf 1008905284120641580) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085556881) (lf 17181925504) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443449529) (lf 8560262102494514708488) (lf 16443449529) (lf 16443449529))) (node (node (lf 112711552868493) (lf 6641512492847125954576) (lf 1153055653616320560) (lf 112711552868493)) (node (lf 1071961176664260750) (lf 123158187802688) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101272217) (lf 134150821412912) (lf 15101272217) (lf 15101272217)) (node (lf 3490065) (lf 7969876223440722624526) (lf 3490065) (lf 3490065))) (node (node (lf 99516339626131) (lf 98966247473176) (lf 9445777919608686968920) (lf 99516339626131)) (node (lf 2056381) (lf 747682759690207244) (lf 2056381) (lf 2056381)) (node (lf 15906676933) (lf 1130537660848177232) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 1062931982679670806) (lf 3514795) (lf 3514795))) (node (node (lf 1286299) (lf 1008905283181117470) (lf 1286299) (lf 1286299)) (node (lf 1459221259480481796) (lf 1130511268542185492) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 17114718439) (lf 107761266884616) (lf 17114718439) (lf 17114718439)) (node (lf 878307490654584856) (lf 127556503011396) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 13356032135) (lf 12080930868) (lf 7969885243834116915238) (lf 13356032135)) (node (lf 128104447402149) (lf 98967723868206) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311307415701) (lf 1130533259848810532) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089087) (lf 9395634188) (lf 2089087) (lf 2089087))) (node (node (lf 87420906365067) (lf 756683907067609104) (lf 7674737355146901635140) (lf 87420906365067)) (node (lf 12148170899) (lf 1144037465016746070) (lf 12148170899) (lf 12148170899)) (node (lf 14967038111) (lf 1071957876786708536) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 8707908115977032499214) (lf 3227941) (lf 3227941))) (node (node (lf 7822230220957885309060) (lf 92369446305832) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499765) (lf 1062934733606715404) (lf 499765) (lf 499765)) (node (lf 6912794663) (lf 1099005862830047336) (lf 6912794663) (lf 6912794663)) (node (lf 3482023) (lf 8707800033984021921814) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552459926) (lf 9371909846634584522782) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453701) (lf 1130493676490096662) (lf 44535120453701) (lf 44535120453701)) (node (lf 140753462198504) (lf 9445471630853560107016) (lf 140753462198504) (lf 140753462198504)) (node (lf 13691486275) (lf 130855843250256) (lf 13691486275) (lf 13691486275)))))) (node (node (node (node (node (lf 155655) (lf 139651064234110) (lf 129756868477016) (lf 155655)) (node (lf 1351843) (lf 7084324435803647606824) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 1130504671606538262) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990771) (lf 7674593206973476683784) (lf 1990771) (lf 1990771))) (node (node (lf 40133852274697) (lf 1671235) (lf 9445669805729839185958) (lf 40133852274697)) (node (lf 128105521160357) (lf 117659421818926) (lf 128105521160357) (lf 128105521160357)) (node (lf 1098997070630109332) (lf 1107975678689460260) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140204310388927) (lf 738667307924226060) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 96217938911371) (lf 774698305577123856) (lf 9076689904751377694788) (lf 96217938911371)) (node (lf 31339638579237) (lf 698139315229851656) (lf 31339638579237) (lf 31339638579237)) (node (lf 141302345441489) (lf 891820488761327684) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211559) (lf 107762072190996) (lf 3211559) (lf 3211559))) (node (node (lf 10256777027746147745798) (lf 1144006674798854184) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685058221) (lf 1130537656284774412) (lf 12685058221) (lf 12685058221)) (node (lf 16577847527) (lf 1071986464089030764) (lf 16577847527) (lf 16577847527)) (node (lf 3342709) (lf 8707908120375079010326) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1597587) (lf 1144021518340046878) (lf 6789149506826970382372) (lf 1597587)) (node (lf 125906229502117) (lf 105564391079976) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980235) (lf 1153059503383511062) (lf 13758980235) (lf 13758980235)) (node (lf 1103514964915290292) (lf 7231952413996934955016) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6198790635083801870468) (lf 123158188548160) (lf 1107986671322202160) (lf 6198790635083801870468)) (node (lf 1417261) (lf 918839889179967540) (lf 1417261) (lf 1417261)) (node (lf 135804116164807) (lf 1130531060959739942) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105537) (lf 82472901722126) (lf 2105537) (lf 2105537))) (node (node (lf 44531361882121) (lf 14228258832) (lf 7969930297422576746566) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 1130512367248523272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1876163) (lf 1153029267149291588) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 8707800032884510294036) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301653) (lf 13691486280) (lf 31337759301653) (lf 31337759301653)) (node (lf 1144019871287591070) (lf 1130504671069667342) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15638257833) (lf 639585917098639368) (lf 15638257833) (lf 15638257833)) (node (lf 3539327) (lf 127554489745446) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221568645) (lf 116559508168744) (lf 7969876235535350530084) (lf 13221568645)) (node (lf 1035923583082487970) (lf 1008923975550156840) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 5436399631) (lf 16846094424) (lf 5436399631) (lf 5436399631)) (node (lf 17249001705) (lf 8707754990291166740488) (lf 17249001705) (lf 17249001705))) (node (node (lf 86321394720907) (lf 117661971955779) (lf 972891874627551280) (lf 86321394720907)) (node (lf 26941189316623) (lf 14362001480) (lf 26941189316623) (lf 26941189316623)) (node (lf 1549287205854838808) (lf 138001997414448) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3178761) (lf 738668407435853838) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 92369177608216) (lf 9445804931310846591046) (lf 1204243)) (node (lf 12953526425) (lf 1153059502443986952) (lf 12953526425) (lf 12953526425)) (node (lf 7852630117) (lf 1153030366660919366) (lf 7852630117) (lf 7852630117)) (node (lf 3342663) (lf 7305649325995941199894) (lf 3342663) (lf 3342663))) (node (node (lf 119309428007063) (lf 1008900885134540830) (lf 119309428007063) (lf 119309428007063)) (node (lf 1597507) (lf 1153059502846640142) (lf 1597507) (lf 1597507)) (node (lf 15906726061) (lf 7231799291609604079624) (lf 15906726061) (lf 15906726061)) (node (lf 112159850258448) (lf 107764488110136) (lf 112159850258448) (lf 112159850258448)))) (node (node (node (lf 4764917767) (lf 112163273670700) (lf 936839987327270950) (lf 4764917767)) (node (lf 26940786647049) (lf 7896071249239915102252) (lf 26940786647049) (lf 26940786647049)) (node (lf 16309199059) (lf 828752501791981604) (lf 16309199059) (lf 16309199059)) (node (lf 1153056760913527000) (lf 8707908112678497615880) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 7526974222789667537028) (lf 6346391609265000529936) (lf 8560172056890246201400) (lf 7526974222789667537028)) (node (lf 26941189365777) (lf 9371909865326282195008) (lf 26941189365777) (lf 26941189365777)) (node (lf 1826971) (lf 140754333728816) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 8560181040999756775438) (lf 3277079) (lf 3277079))) (node (node (lf 117108525703317) (lf 117657945423896) (lf 9445831962804215513176) (lf 117108525703317)) (node (lf 1466539) (lf 1130504670935449612) (lf 1466539) (lf 1466539)) (node (lf 9003074085041038983332) (lf 1130531064315183192) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211625) (lf 7674674279463350894614) (lf 3211625) (lf 3211625))) (node (node (lf 103364630364308) (lf 14228373534) (lf 103364630364308) (lf 103364630364308)) (node (lf 1026937276495052932) (lf 1130522263658627092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960233) (lf 129751499767816) (lf 16040960233) (lf 16040960233)) (node (lf 112163273506840) (lf 114362497499206) (lf 112163273506840) (lf 112163273506840))))) (node (node (node (node (lf 1138821) (lf 10940039198) (lf 130857453863016) (lf 1138821)) (node (lf 1351717) (lf 1008900885805629480) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1130512368188047382) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880275) (lf 9445480638052814864392) (lf 16577880275) (lf 16577880275))) (node (node (lf 79791760533807327459983364) (lf 1835171) (lf 9445705834526858215462) (lf 79791760533807327459983364)) (node (lf 1044936279962468516) (lf 7896071250339426730030) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 65426915254343) (lf 137999849750566) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445881521099197104318) (lf 891789696731316236) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 783705509597364358) (lf 95667175669776) (lf 8707800059272789360708) (lf 783705509597364358)) (node (lf 64324987297813) (lf 16845438984) (lf 64324987297813) (lf 64324987297813)) (node (lf 140752589668560) (lf 972885282054144068) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326247) (lf 127553281785876) (lf 3326247) (lf 3326247))) (node (node (lf 118208171548823) (lf 123156846313516) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362592303) (lf 1130484879860072462) (lf 4362592303) (lf 4362592303)) (node (lf 16577781927) (lf 1099009161364930670) (lf 16577781927) (lf 16577781927)) (node (lf 3277175) (lf 101166076067876) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1409359877) (lf 783718698635870248) (lf 8707610890496253411364) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 117659019165736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886871749) (lf 16845684774) (lf 130305886871749) (lf 130305886871749)) (node (lf 1684415537856004198) (lf 8560117987306438590472) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 756688309946753158) (lf 13691805768) (lf 972885277557686320) (lf 756688309946753158)) (node (lf 59926403915789) (lf 963869282075738164) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609976533143) (lf 1130534359494672422) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 90169483231246) (lf 3187075) (lf 3187075))) (node (node (lf 10035389090457605750796) (lf 1008911879311458320) (lf 9002947965552190685254) (lf 10035389090457605750796)) (node (lf 35737953542185) (lf 1130522262853320712) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892547) (lf 972886381565771846) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 9445831925420820168724) (lf 3473729) (lf 3473729))) (node (node (lf 48932092846103) (lf 1144031963566293078) (lf 48932092846103) (lf 48932092846103)) (node (lf 11806208975238779568176) (lf 1130512367651176462) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908905) (lf 7969633025762309292040) (lf 1908905) (lf 1908905)) (node (lf 89620667826192) (lf 140748629475366) (lf 89620667826192) (lf 89620667826192)))) (node (node (node (lf 11074183301) (lf 123158389915688) (lf 9076689887159191650340) (lf 11074183301)) (node (lf 1384489) (lf 783720897994670124) (lf 1384489) (lf 1384489)) (node (lf 183625824469006) (lf 16846258284) (lf 183625824469006) (lf 183625824469006)) (node (lf 16577798329) (lf 7969930263337716285448) (lf 16577798329) (lf 16577798329))) (node (node (lf 112710479093899) (lf 1144031961552699459) (lf 1062968266563715120) (lf 112710479093899)) (node (lf 91277957943850287122169870) (lf 1835212) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441764505) (lf 138003205521456) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293449) (lf 9445480641351349747726) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 7895963151853741735960) (lf 9445705857616602398800) (lf 14161207443)) (node (lf 499763) (lf 1130484879725854732) (lf 499763) (lf 499763)) (node (lf 7852564517) (lf 1044949473161969744) (lf 7852564517) (lf 7852564517)) (node (lf 3424599) (lf 8560036930209727168534) (lf 3424599) (lf 3424599))) (node (node (lf 119309428007049) (lf 783713201413275678) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630403) (lf 738675560972320788) (lf 1630403) (lf 1630403)) (node (lf 15906480301) (lf 8559964864919107715080) (lf 15906480301) (lf 15906480301)) (node (lf 963849490866397200) (lf 127555697705016) (lf 963849490866397200) (lf 963849490866397200)))) (node (node (node (lf 11208302727) (lf 95668450951214) (lf 1098969576328527910) (lf 11208302727)) (node (lf 57727112224777) (lf 1144008871808401452) (lf 57727112224777) (lf 57727112224777)) (node (lf 16309182611) (lf 891802896575283236) (lf 16309182611) (lf 16309182611)) (node (lf 1153056760108089528) (lf 9003074032256896827400) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 7527046286980976582788) (lf 711647910793822224) (lf 8560181064089500958776) (lf 7527046286980976582788)) (node (lf 35737416605737) (lf 1144031961552699464) (lf 35737416605737) (lf 35737416605737)) (node (lf 2056395) (lf 1130512370469748792) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 8560226076996030562318) (lf 3359007) (lf 3359007))) (node (node (lf 99516339626117) (lf 116558433681432) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 1130512367516958732) (lf 2056363) (lf 2056363)) (node (lf 7047274567) (lf 1130537661385048152) (lf 7047274567) (lf 7047274567)) (node (lf 3342697) (lf 7674728322658879438870) (lf 3342697) (lf 3342697))) (node (node (lf 1288063580368977934) (lf 918839887703572510) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 98531217821732469624815622) (lf 1071941933398343700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927441) (lf 6125057697579801018376) (lf 16040927441) (lf 16040927441)) (node (lf 1144021517937393688) (lf 130855172161606) (lf 1144021517937393688) (lf 1144021517937393688))))) (node (node (node (node (lf 1138823) (lf 112161126072350) (lf 135255768875116) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 918829992769863720) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 1130522263792844822) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852679221) (lf 936823494652854280) (lf 7852679221) (lf 7852679221))) (node (node (lf 79791760605869320014209028) (lf 107215269199936) (lf 9445831935316424818726) (lf 79791760605869320014209028)) (node (lf 1044936279962452104) (lf 963865983540854830) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1540279456911376406) (lf 1130511269750145062) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 211114890608704) (lf 7305793435686459179020) (lf 211114890608704) (lf 211114890608704))) (node (node (lf 1187857) (lf 954858788178214928) (lf 9445669822222513602628) (lf 1187857)) (node (lf 103916265447573) (lf 1130494775062216712) (lf 103916265447573) (lf 103916265447573)) (node (lf 876647) (lf 1062957274601717828) (lf 876647) (lf 876647)) (node (lf 3178801) (lf 972858889278455828) (lf 3178801) (lf 3178801))) (node (node (lf 711652314142883974) (lf 1278024) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523341871) (lf 16845488142) (lf 8523341871) (lf 8523341871)) (node (lf 1621353597059760200) (lf 1153059509289091182) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3219847) (lf 127554355527716) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 11275624488) (lf 891802890870849572) (lf 2483134469)) (node (lf 10847144907794660253730) (lf 7896071247040891846696) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 130306155323533) (lf 16845832248) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114783975) (lf 8560172030501967134728) (lf 17114783975) (lf 17114783975))) (node (node (lf 13624254603) (lf 139651063988296) (lf 1153029265336860720) (lf 13624254603)) (node (lf 130303739076749) (lf 12885491776) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798002144061571222) (lf 1130538757541249062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3285391) (lf 107761669537806) (lf 3285391) (lf 3285391))) (node (node (lf 114908697059465) (lf 116561923932176) (lf 8707836089169320017990) (lf 114908697059465)) (node (lf 1405154423310975000) (lf 1130533257969762312) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1925283) (lf 1062958374113345606) (lf 1925283) (lf 1925283)) (node (lf 3227973) (lf 108861718052886) (lf 3227973) (lf 3227973))) (node (node (lf 48932092846089) (lf 92369580261406) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705568816) (lf 1130522263255973902) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15906726091) (lf 7305577260705321746440) (lf 15906726091) (lf 15906726091)) (node (lf 783715955024183312) (lf 13959299120) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 1006706695) (lf 783720897659125804) (lf 8781623046772594769956) (lf 1006706695)) (node (lf 57727112241189) (lf 9371729710346070769708) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416017) (lf 16510050422) (lf 5436416017) (lf 5436416017)) (node (lf 17248985273) (lf 9002947931467330224136) (lf 17248985273) (lf 17248985273))) (node (node (lf 112709673787525) (lf 6198790635077291409424) (lf 1062977062656868400) (lf 112709673787525)) (node (lf 855780147877691534) (lf 139652339056726) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101272277) (lf 138004547862576) (lf 15101272277) (lf 15101272277)) (node (lf 3162383) (lf 1152999578522746894) (lf 3162383) (lf 3162383))) (node (node (lf 86321931657363) (lf 1008900884731887640) (lf 9445831958406169002064) (lf 86321931657363)) (node (lf 1548467) (lf 16845471756) (lf 1548467) (lf 1548467)) (node (lf 15638241477) (lf 1071971070926241872) (lf 15638241477) (lf 15638241477)) (node (lf 3277145) (lf 936831191234248726) (lf 3277145) (lf 3277145))) (node (node (lf 7969822186296669536392) (lf 9371729702649489375262) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1459221259681833026) (lf 137998641790996) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 8523735087) (lf 91268592222216) (lf 8523735087) (lf 8523735087)) (node (lf 810737553325326360) (lf 108864805060676) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 13355835527) (lf 123156980588590) (lf 9445561719338782097446) (lf 13355835527)) (node (lf 57728185999369) (lf 123159530799148) (lf 57728185999369) (lf 57728185999369)) (node (lf 134704470319301) (lf 1044925283906158628) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056427) (lf 78074720927756) (lf 2056427) (lf 2056427))) (node (node (lf 3154255887) (lf 6641584550441164013584) (lf 9445669815625443835960) (lf 3154255887)) (node (lf 11215841098488869093392) (lf 1144031966787518550) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 17114603743) (lf 1130522266074546232) (lf 17114603743) (lf 17114603743)) (node (lf 3490079) (lf 8781623034677966864398) (lf 3490079) (lf 3490079))) (node (node (lf 7822122132367603810436) (lf 774711505353801768) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575917) (lf 1130522263121756172) (lf 4362575917) (lf 4362575917)) (node (lf 7449927719) (lf 1130533264412213352) (lf 7449927719) (lf 7449927719)) (node (lf 3309933) (lf 8560181045397803286550) (lf 3309933) (lf 3309933))) (node (node (lf 122606218043535) (lf 116561924046878) (lf 122606218043535) (lf 122606218043535)) (node (lf 126457193447558) (lf 10403102742) (lf 126457193447558) (lf 126457193447558)) (node (lf 17248919761) (lf 7969732104954111623176) (lf 17248919761) (lf 17248919761)) (node (lf 105564056289344) (lf 118761215164496) (lf 105564056289344) (lf 105564056289344))))) (node (node (node (node (lf 1204363) (lf 963857187447791646) (lf 135256305746036) (lf 1204363)) (node (lf 125905692598437) (lf 810740296735686696) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852041) (lf 1071941933532561430) (lf 48933703852041) (lf 48933703852041)) (node (lf 134706483601589) (lf 1071931485487235080) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 84122371432581) (lf 116561118781504) (lf 972878680487821360) (lf 84122371432581)) (node (lf 15772000427) (lf 105565196386356) (lf 15772000427) (lf 15772000427)) (node (lf 122610110881943) (lf 1130517866820010022) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249067233) (lf 9445669791436188024844) (lf 17249067233) (lf 17249067233))) (node (node (lf 26939175854089) (lf 9371756716550672252944) (lf 8707908145663846449220) (lf 26939175854089)) (node (lf 134702322458773) (lf 1130504670667014152) (lf 134702322458773) (lf 134702322458773)) (node (lf 106994141370981130044981282) (lf 1098986071620747332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178809) (lf 7969885233938512265236) (lf 3178809) (lf 3178809))) (node (node (lf 963857191877664902) (lf 112163072213056) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 17114341567) (lf 1130494775464869902) (lf 17114341567) (lf 17114341567)) (node (lf 1621353597059530792) (lf 6789032397843495747592) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3383707) (lf 11140464678) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 92369916067880) (lf 1153011673150652452) (lf 4630814725)) (node (lf 96218610196615) (lf 963862685005971496) (lf 96218610196615) (lf 96218610196615)) (node (lf 1062963875027697804) (lf 16845946950) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17249001717) (lf 9445615746041636225032) (lf 17249001717) (lf 17249001717))) (node (node (lf 1155085) (lf 15034056867) (lf 1062958370958917680) (lf 1155085)) (node (lf 1062952877763674252) (lf 15033958464) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1777753) (lf 138001057775664) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 127552879132686) (lf 3449251) (lf 3449251))) (node (node (lf 936828446616682632) (lf 85772108103704) (lf 9003056051943247773766) (lf 936828446616682632)) (node (lf 12953526453) (lf 1130537656016338952) (lf 12953526453) (lf 12953526453)) (node (lf 7315726437) (lf 1098987171132375110) (lf 7315726437) (lf 7315726437)) (node (lf 3162439) (lf 129752439291926) (lf 3162439) (lf 3162439))) (node (node (lf 101715094462613) (lf 6420241643651337650206) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231151800) (lf 1130533258372415502) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224444023324234301610) (lf 8707529810309797806088) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 878307490117713936) (lf 15972810800) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 1543626759) (lf 864785697394393132) (lf 9445777891021384646692) (lf 1543626759)) (node (lf 31338833174537) (lf 11543314476) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027432081) (lf 747687708499165220) (lf 14027432081) (lf 14027432081)) (node (lf 17248887001) (lf 8707836055084459556872) (lf 17248887001) (lf 17248887001))) (node (node (lf 95118293049477) (lf 83572547584016) (lf 1153056753127964720) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 116561924325440) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1008925627905638552) (lf 138005084799024) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195157) (lf 8560172033800502018062) (lf 3195157) (lf 3195157))) (node (node (lf 117108525670547) (lf 7084360455804573614104) (lf 8781713147352444665944) (lf 117108525670547)) (node (lf 1564851) (lf 1130494775330652172) (lf 1564851) (lf 1564851)) (node (lf 15906676901) (lf 1107999867945271376) (lf 15906676901) (lf 15906676901)) (node (lf 3162467) (lf 1098960780235505686) (lf 3162467) (lf 3162467))) (node (node (lf 1302683) (lf 9371756724247253647390) (lf 1302683) (lf 1302683)) (node (lf 125908377247941) (lf 891797948303196180) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911023) (lf 108860778528776) (lf 16040911023) (lf 16040911023)) (node (lf 89620398800920) (lf 129755526299716) (lf 89620398800920) (lf 89620398800920)))) (node (node (node (lf 1122313) (lf 116560313475124) (lf 8560181054193896308774) (lf 1122313)) (node (lf 101716168335497) (lf 7084360467899201519662) (lf 101716168335497) (lf 101716168335497)) (node (lf 134704738771093) (lf 1071946881670430756) (lf 134704738771093) (lf 134704738771093)) (node (lf 70927023792239) (lf 114358605185036) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 96216999387275) (lf 918826692624318480) (lf 7969885260326791331908) (lf 96216999387275)) (node (lf 16308936883) (lf 698134917183275016) (lf 16308936883) (lf 16308936883)) (node (lf 17114587295) (lf 1130534360702631992) (lf 17114587295) (lf 17114587295)) (node (lf 3260709) (lf 82473304375316) (lf 3260709) (lf 3260709))) (node (node (lf 1237015) (lf 112161461600296) (lf 1237015) (lf 1237015)) (node (lf 499757) (lf 1130533258238197772) (lf 499757) (lf 499757)) (node (lf 16040927463) (lf 1130537662458789992) (lf 16040927463) (lf 16040927463)) (node (lf 3178869) (lf 9445669796933746163734) (lf 3178869) (lf 3178869))) (node (node (lf 999903581552459918) (lf 1144037461258649630) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933166964805) (lf 747682760361295894) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857723298000) (lf 747672308155727880) (lf 130857723298000) (lf 130857723298000)) (node (lf 13691805852) (lf 134154378182736) (lf 13691805852) (lf 13691805852)))))))
set_option maxRecDepth 524288 in
private def p37660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8142be823aa3fb16148fe5247840a06ac9238094a5b30b1c11c52d7858a045296ac3cb0af2123c1f752d3860a0cda968c7650b354b3e1d284ff03f91dbe3b7870ea59b0c3490692a8a597003400e856108f60f9a964c47d02ed4b1e3ad870ca58b1d14960d2c10b2d4b0e271843a893f161c31e85330bc9126e24f849b09e54b063ad876ca57f48743b252bd859208e2912c3c90a9a0f6a25dc3cf244912e625c84e109754aee03e91c2a573119425b52b78c16158429d52b58ac211ec913475f879a1d7a3b7c7270ede1662744c031005a3a22959c579092a0fba958d28100ba1db4957c0930d9f1d6c36752ad838a01b405643f98b1a01c41fc52ab808204cc933521184064842954c205253d4a9e1028261047648bc2cf52a58bca1a6434646d981f61c243c686d8a54700440068196a54300340cc529f8ae2019411d43f3879e0fca94ec2050292069c11d818725371c2c373c77b0dcd4a6614580ae865701dc1fb432786560d5c193529789ea142a3a4c07d0e914a560b38486a52712841f952918a3e18b43b087970f154a3e34a8a48833f067c78281b31f99067e0d881b71e19066e0cf801903354a36946928f1f2e09ac7e7528f84de09dc7c7528d9bca376c1368dd48c5f1e543c4862ea51736d46f4830f1ba94a26103804b04514a1e199832f12c54a160a58174a507007c067917ea50315bc2ce527f8aca08c293ec47909e549ee05a80e483ff0d6c1aa84f903fd49e60a58198a4ef1a94288517da2fa0b3a93ac7270edd085e1018037055e085a939c14b02f549c61a2926f8d4e02c2936c5e50bfd49ae05a810ea4d302d40855267816a03a28c5c1df231613ca126c2090b1e0932932c345016107a60ee81e8a4c70d141dd526189f2142a92fc0b501cd49760f181dd01cd496e2338612a4b31d9c3c0c7970f01495e05a810ca4ab082c14e8028a4a70e6c1dd5251803614ea91dc0312475493e1e5806907dd493637f87838ef61e0a925c35b06da0ae2924c2090b1614ea923c23b248b044c3635243829e126c238524184fe162c0378248a47f01ac0a0523d88e6489a91dc2030812095402d82172473024437dc6fb246f1e5c36452358ed21c6e3c6871aa467166c918c239245f044c3b247178f2a1c5a39fc73f0f2a1b1a916c421080e2c9a915c29b05ad48a6680830917e5489e1e69225808e0f9a911c53b0cea183c2795221871e0ec21ecc3c907b1487e37c921d8f2a1cfa90dd21b243a3e9c1288f96a43b09a412e8f8aa4373e347dd82571f3d486600280c2a42f080c10b521580da02a2306c6750c19484e1e4854308260f62306c60d09e54846184854500760862907c543082e1672906c3370e0a1e5438f520ba41604a408d8ebaa41739dc0918e7ea413052c0bb40ef89fe0e9434740eb81d6003c07751ef872a03e40f946bf871e47ba0fec1df03f90f1627b86730d460e7c347417d8d7e1bca0bcc179002205f21e1c207008a158c18d8285045d02c61e28355078502be058800d015d481e02883e2a40b1b24359c00b0d661ac22ddc5bb0851480e05b842d01d10fee03d83fa8f2719cc319868d09c2184a376c7930dd90fee1e784b10b1a0fea900c3a30d2147fe2ab83e0a3fb0824140824aa3f3017409291f91f6947ee2a28216a3b70f3c8ed51f9824a016c02a91c31f3d47de23b84f2a3eb15ac2cf51f38c4a19b28f8c05102f547be1bc83b48eaf477c39046b78d6e1d5c26351ed82960672348c6730d211c8e3bd872287eb0f3c1fa51eb879a081c0298028a3d31194279519da3ae131a3c2d1e50b39001e003800123391b7e3cb86de8d771aec3c251e797862f0427951e5a3be1d9a8f1c56500a60f928f0c75b0e7546760aa919d098d477e3cb86fa87eb128c1fa51dd8b0647428edc4a307f147660a58703809e0c7c0bd46bd8d7a1c0a371c6bd0dc502f60f180bca3af1dac8eac77b0ead474e1e783f4a3a30f3c1fb51cf8b1247362c882d8a3870f3c8e151cba3322e828e4c44d238f1b0437a51c58ce609342c5858f0d21470e2c883f6a383163c12551bf841209328dec14b032d46ee1c581e6a37305c40af8028a36f056c0b58028a36b0a6c16e51b3879e0fea8d8c3cf0b220fea8d7c2090b2209328d6c385078146ae39b86d58f1a1b528d3c1dd234d46a60aa87390dc31dec37047738f1a1dca8ced19d0dbd1d3e3cb87348e93164412546c18d821d22388c79b0e211afe35f874ea34f0e140f451a58e761d6c38051a38706463a8d0c4c7233f1cd48cec7970ea91a2e339868aa3371cd43cb8766a333077c0f1810ca32f0a6c16c5195810a376219ec33d22e5464e07081e8a323082c1068372a31f0a6c15f46dd80d602ac007810c825f1b0436d812e8d871b0c36e518d84360e1c15c518b829e07f28c4c3d107a613ca8c3c3cf0b1201ec1fb518585360e1c1b95183871205941db518181f223ba8bfc1e903ca0e240bd475f8ac20f9a398c6f902271e5438241118222005c08946c58d8a1cc2357c6af0ebe147a8bec6830f461c4e3be8712a2f7052c014517983be07fa8bbc465090d1e663cd87988f3f1ca4377c79f0ddd45d63d286f78eba1bda3cec79f0f3945ce1c083baa2e30e1c15d516f876a1e743cf8728a2db077407183b9871607a20f3c1dd02ce079a1dbc1dd03cd0d361dc834d076d45ae2df836d09e5) (ReplayFast.packedGroup 6 0x4ea299fc065267d4eee3b38596a45f48bc9ba45a18b424dd29dcc74f276f1d9c2cf53b5874a4ece27f9178a76316d43b153af8eda167a2d0c1130b414eb63a78767241d05860b08150a75715042ce53a98072484a9d3cac70306278a9d2c94b147e060c4dd53a38a8648c29d0c2c704714e7e023939d8aae0f929cdc4e30a1d4e660898234a72f0e141db5059892a41627a6cf49091e3d329cac2fd02a14dae141806f0155410626d83e6a05b40b4820902704ba40d2827c4910926413a757d36b1d5d4e4e1f283e30ac2121a2d0c7650b3f1684289859ea72313e40fd538f829200d405986b2a6d74e2c9b58f92a71b12043af538b80e2474a9c4c07125654e1e27f8200a70b109c05e538398de31c427953818d721c329bfd19b26e548be9179372a6fb02dc21885baa6f74dcc2a1803d26f31d9c9bbc74f07b14dd603082c70ae208e29b9c5430b354dc62c491b2a6df1d942cc536d8ce2182c337536b888e3e429b2c55d07c916b62d6864d0cb2184c29d53598ada18242cc9259a4b218629abc0c700514d4e27c9178a69f1aa405852b7a56e412c2039052a66b1384243502da66a40ec12c902ca66b09841399024a657162c1245045a08a412c1fe9046a08b10442029044a5f3150c94052d98a7e1662005c6e100154ade20e840520994ace2c191b28c1b462430652b180d64742923c40f256148ce12f9246a2ff07748bf52318ae248ca8fdc53f26b147162b89230a2d715c49ab479b8ae24d3a38bc0690e2d1e5e10491c48f2b19dc8b5478f879a4d4a3c6c40b26551df602b93348ef7016c96c451580ca14523b1c3cd256d1d7603492f88eb70f2c959474d840647ea10ac2030429084e10182128433080c10c43d787920f5a1eec3c907b908f6102823c846b081411a43ef87960fba11cc205047108de10282368e97105c9b247278eba1d2a368c7270da11ae63ad86b88e8b1d6c3a246db8efa1b6a1a9c79b06a51c963bd878e8da71e343a646b58f2e1b4a356c7950d59147e3b1851e86a71c941a9400b8d6a002a356c6ad00151ae635c800aa6d316241f9529789964a5a94cc1cf25314b6e03492daa5db1034976432b879e0caa93fc20724fd49061049240a4b719d492d42178a96085a921c3d3248516ee1e885baa42309b49085207879a481a1fac07b07e947fe1e691fea3b701ec8ed43b983ba0ee20a8c1e102a1184e33a8612854b082c15246898ce61a22346c6730d191a3e339868e8493082412442478412091a214c3d1085107960ee81e483d707740f54231840e08c2117c207045d08ae103822a845b081c1164245841209121f1c3cd07c50fa61e683e88b7f19dc2df4303841a0c0a238c3d308e108a6103822883f7077c0fd420183be08020fcc1df03f10f961e683e487c30f341f0536780f247028fec07923f903be33980eea35f01f48d751e3879a478a9a9c43507c94c8e23284b2a53f0624014529b81fa00a28cfc41726a51e26305863c847715c4102934d04750b0e2a1873b26c90af615e835905851326912919f09911ac6032820526464a6c94f451d8ece1d943cb87950d621e24005851d0c614d9601e83daa4670974919536380e24d862c491d0a6bf01c48e143f9879e12841fc52f58aba4bd29aec06f049708242c5824aa6b701bc13f91c08e1f1c9c387535984e6166a99fc261267d48c612e820523ea0b24918535784ba167a919c205059248ca960c04725591cee960873aa6ab067400f810ea40313ec9005353807a483c9a8d19b07b54b3613092cca69f0984970934da45e16729a5c00f021d4d26104858f048d470610491c0a52716349495347860a05521edc3c90a860f6a99bc3cb266d4a9e2b892a6a68b01ec8d8460d8c1a13cc0a78470a68701f48d85341840a08ea99fc2050ae208ea99ec11901214cee03c824ca67300bc0d98092a66f12441f752bd840a4af299ac57125b14cce05b84f2a66301dc8d9532f8a8615ac2cd532d824a0242995c54125014ca68cd9280a4eb1b4493a859aa64f49d436853258e6a024a991c1490352061a989c1c926254bfe922808ca5e312b4978529d8e1e147c39387628f2301ec97f447588ea13ca3b0c06525391ba62c183f7879e01c41fb40098ae616cc318878b0f221e5c39387610dd2147c00481868ee31e5c3b85321808e155c91384db01594c7e2a686188daf1e5436b531d855a1524981531b8e0a0bda98cc115058a0bda98bc01f02290be610282f8a62b072c989c04301594c462ab9236a61f1c3c30c87270f0d4c3634f930b89ee143a91bc47d246d4c261cf86a107814b66102825b25b11c5e24883cb04be15f438b92daa60f072c02180a88e9308243a452eb8c624bac3875305837a02b2963c0ff00510f9e1e683e68e2f4b1c1f742f984720be4382c7170e091b963ca86e48a2b1454289823aa5eb0f3497a53038b66170a980c149030d4bfe2c191daa5fb14bc2988028a5f70b1408752f987964acc96d92c7a58e1d1297bc3cf0aa64bd6026843907c94bce21884f2a5e3129c27952ef8c6614ea976c05d25a918b633f862ca5d71c9c3c852e98f2e1d8428f52e78412092a35dc6bb0e754b7e3ca8788812f081402d92de812b02540008096a5cb0f2401983daa5bb06fc8f65237879a4b7239ad2370e694b8e0199224a5c3081496fc57b04754b7602883e6a5b7)) (q (ReplayFast.packedGroup 6 0x2bfc5a6841b26f5560e0f181df012a529c08b810d16911ade24786b725a908ae18d822aab03177c8e8557f8b8a172c29d557d8aba156c241557b8416082416b5579817602d4279835d03d155de0c98195005155d618f9556aae70f341e8843aaadb0a6407b956caae313f40c781faaadf13f40c781fcaadb0b9cab5c3970bae45f2ab4c0e103d5559e27484e3096d553e267954eaacb443472884032251558e1fe84151c515586290852b0ba217faaafc4e3087e10f40289514aabb11f421e45b78b6e10a2aadc4d129ed556627a84d10a1540be6fc905d04c640baaabc563046155561d182df8c7213ec34642db85be0d8416d555382ce07920b2c38902c9554634f954d8bc25532aa7c167090955361d1868eaa9703e4167c5d7059d552606d81e4aa8f1a94286554582ae11b40a8554387360e141a386a9077d550603a8244aa7f0e64341553d89ee14320b2c16503d554ee2af822caa7305343078470aa6f01e48de530b8d464c2aa99d533059d54d62af822aaa671bdc38a530d88b64c32a98c4f70d361432a97c5630cd954b605283490b5e0a5aa95c4dd0a1954a634d84f72a4f118428755258b9a548e2e3853aaa430e4c340551f89ae53daa6dc6a729b554161c580d903d6055c0b18099014a4954a82551b81aa546aa8ec4dd29ed546e0648028aa33138c21f551788c20512a8ac55d07cd53de35294f6aa2705b4243551187720edc02480cd02ae00a2a87c56107c954362f083a305b2542e03a82dca9830e2ca60550988d20542a83c25520d5541606c81eb057e0ae40b195038abe08baa80c21b064553fe1c194d6a9fb119425a54fb8d4e53c2a7cc347269d53de2308510a9eb13d4269850ca9e705b419254f1868e02c2a77c141028a0ae403594c7850a531aa76c5cf01ba0afa8e3d1c7089d53461d094d0a9d70e6434094e9a2ea07caa73c58d07e553962eb8682a9c70e7c35183c0a9c31aa4a6d54df89ee534aa6ec173076d536e19f80b0a9b313d4268850ca9af0e6c1e054d58d52534aa66c4f52999534e26b850ca9a304149a954cf89b21432a66c4cb0a19532e3549264a993161412354c7808a02b2a62c58d07ed530e21484f2a98303640f454bf890e120ca5ec05126c952ee0278228a973156411554b7845608a4290800d049152d603d91d2a9671b6c37a473f80b610342be80930e7e0fbaa58c5512845528e13294a2a34306d401e91a107b1235646d80f911a952be2ac94ad808a08b2a55c265284552a6a1d830b0ead529e02b811f011952960d894210df602529f2c14b038201249f254a3807e50ec8d29224a9431b1ca4fc11325b545ee039917aa93b04ac04a549b8afa08e2a4cd423024a48e2a4bc6cf0129525603a93d08e0711fc381531780e64c5c0d054938062049491c9464a3f3024c8fc8094a92315c49ee548f81221b3c3b69280a91b0eb40588a32a91701dc9b05325a64a4892a44c14511fd41062ac80532081521e2b2878ea0b301d482c54858ae21672a41c57100ae5206363947f82264d02a3ec02f08320f62a3dc04b045951e6210859ea8ef0c2410954558aca5152a3ac2670a9e0c3c04694738df60862a23c04f288d51c62a893daa8df012c09f546d828603aa19cc3ad067151ae03c92e6a8d3013c2b1831f045d519e02683e2a8cb1514a1154638aca014c1f45461a75e0252a2fd3af012151762b7840f0062516e2a29452a75f1b3c9d747858a8a15ac3c29422a4eb49d499ec02d00ae4cf2a2cc2790e91515e25191b0a8ab014c1f35453a4ea0242a28c49d093213ca370c6e10431513e367876d23e9513623e9206a897155c3c7538d80a24e323c7c04d0f1d512613e93fca57b15dc95e5447850e1564a22c319045d510e03e91dca88315dc3bd543b861650eaa1fc07b23b950f62c1832aa86b15dc0168119286950ee2a78218a87315441ec5437884a16fa3abc757066d1b863708154a86b0b34a19c0912863491411c542f80f24ff2a16c591049150ae39f808ea85301bc0565427880e166a90ac1c5242950960358133016a4beaa11c0370552485aa10c03d06120862a0fc04505124ab2a0ec0652681506e251938aa833158c1175417a3ca167a91ac2f7246a167aa0ac52123a1504e1c3918e88870374221541183160542a07d3610bfd503612e82c71429502e03681c301595026144940780de4ff2a02c5590459500e9b091dd0bfd500639e86bd04310be603082c70ae20be29ffc7850e994ff62c292e6a7f7159411753f983021ab2477c93511c2060c47753f787060eec1b082bea7eb15941164743a66e124435bc6b70e854fce03681c3014d4fc60228228a7df15143c253ed80e202aa9f5d21127d3477c3b385988dc31b8437f53e7808e02aa9f2c47f02f54f8e1c483b6a7c300fc2a293dfa6f2166a9eec5450b394f6e01f83d8a45f15c491753d98ae2098c11c533980b6098c99c53d7a5f64f5600f819ca5f715f4034811325f608e29e9c5cf0bfd4f46169932b8b1646fa94dc14b253649e282cc2d326553d367a6849120b14dfe9bf93a8a79f1d9c3a79212a77b150c9de533780ce4cda9e6c2a30a754f2e0a88028a09f124c3184f47a09e3d1a9e4c39d07814f1e3128482a35715240598039055a030c8d583d8a78b120c0bd45a184ba16829e1c53f25894f061ac81e8a77f14fc2cb53bd8e76) (q (ReplayFast.packedGroup 6 0x9f46bc841b246956360f181e123d60174ac7958d2b1634eaac7d58b16d9563615682f70e321dc498e8d072b1716441955585805613c427384ed18f62d6463f81252b0a0bdc38c871d0ee21b3c98e8c6b00a22f3cac6808d00ba562aac6c1e103be068c0d28d17832e2fea42cc8591a2e30a2ac5c32b270556162b485910b0a31bc63b805d0a7e103ca295301a64e02426c3cb11049e568413a82490b0a31da68bcd1710b2361c12795a104ce09a412485851661361e6c3885918a231ec10b86fd0e3632a40f181df022a2e526c3cd17101621646288c7b00562d6457f854b04ce485c37c81131b0e2d7402d92bc9b0f2d642a5802b04ce485c8ef87671b0e2de42c291be9b0f15ac2cd840f235e2db26bac059034a4c0269bc1e303be566268bc4f11016011c220835b06da0afc42c8c7b166932a6165811b05ed29d608a91e690b3216462848758b0a092242cc4f103c607848f584411016013c022802b06b60db415f887514ea2da457f8b4d0a9221645ae82490ad216145bc82752b09216612d885894eb078c0ef82ad14a229d408a95b294eb294427383630492163c34885d714e921d65be8874977b0b242bb805b05ee1c1411c4b7d855a2cd60ee898c90eb093c027804503c607848f5802b16d22bfc5a6854910b22d7413e8b790ad6561242cc1e303be0b242bb805b04721c1c386874f0d9e51f45ba81151692112ca538b6d034a0fd45a8480b86b60db415f84f103c20d8c0f1880b177a081c10791eb2b2e56c40148441079e216443a82ad2b1e2e045b48b6d16ba563416c82c916f20a2457f840310e121d61e784f108820db41b18b7d1b0e345c69b8b3505b232a41648874966b15d401c824f04f609f459a8d75024a100c02e959a90b331341ad836d057e13c40f181e1177a47ac2208207005256c4107880b06c6563c16c8858977b0d6c1b682bf177a56a463d95a290b321640f181df022a07840f195b30412569263dcc7b2b162df2ad4cbbd10160d6c1b682bf09e207841b181e308820f34014820905b23354ad9885918f656a45be4c7b85520ab463d55b3ab660b2c1638cacab6713c427384ed173a0b248f34cd583c6077c08a4bbd90160d6c1b682bf09e207841b181e303be33545b08cd918c656cc1578441079a00a410482d9191a216416681151741202e1ad836d057e13c40f081e303be2ef466a8b612b62318c15795b3087e11041e68029041214c44058c8d2b6a093c8e88217198a1be42be8069022608e4162811501f22e82adac209191a20a412b85ef19a156ce63182af2b4556c61ad836d057e13c40f081e3040e47acacb8029088233041e78cc5115e10042018cd105122c62ad6cc95058e2ea2ad4cb5d16922d6416382ab10b1565e0f081e32b5156561278b5d04a209745ac940516f12ef65de835b06da0afcaca84f103c2078cacb82ab055a2d6410391eb005211045b483cf0a4e2db4116824f2b5a2dc4ad7c3fd115d56b615683cf16da078c0f082ab16b247ac5b484f108822d741b683632b5a0b5c5a482c710e956b6034857d1aa62bfc01984032867078c0ef811523320b1408b9432ab574914048559786b60db415f84f12b2e1104ad155a9845a081c2938028ab4f0e441d955a590ce00a2ad1c1e103c6219c4328028ab43568412882671629568662f825b1621567eacf826904ba317aacfcc7704a23292acbc35b06da0afc0f181e1079a00a429491eb177a5654278836307ca10fcad095a31052565c5ae85ef0522354cabd959f1691568e13482510bde3292ad0c1e303c247ac614559f858e2162acbc1e303c20f34014882903be202c8f583630a96085c37e91df0ee61d9c2f782911aa655ec42c80f90b862ee46c5c5170b31354e09b9198977b0d6c1b682bf2b2a13c40f081e316fa32a46a98029040e14a42988c7b04a2362c68b91d11a6e0f9421f8bbd0e0e477ca3295969b1732a41038c7b04a22df429894b10df2044c5de91d11a6d2ef60f181df0afa01a45de4d5386b60db415f959519522df40f181df079a0f3c68b8d37007215f40348d5318f60aa42a88251242e362c37c4d5399520f3c69b80690afa0f3468b80390a4e078c0ef822d0462093c6a98d7505122cd4092840301221b1c6c5c113177b4e8411c92d71779354e1278ca9079e34dc1e68d17007210042a18d8b1aa656768f083d89aa701a42be81e303be1c343b693750472509c5de82c51aa6566609b810a9b170f3468b83cf1a6e10042c9824f195201a401c8b35052a049418d80911b161b243a79224ab2b13c40f081e3041200a41e683cf0a4e1104aca8b7d1a2e34dc01c959918f608b4127827b04fa2cd46ba8125083601742b7959b8a86514aaccc2a910cd565e2f78d74ab2b13c41e684412b1e0aac433559384d24ffaac8c26927d21d32ac7c527079e0f34ac782ad10cd563e5b48b6d16b21524116824f04f609f457f8b790066106c2b793deab1b2e045be853f06b60db415f8b6103c20d8c0f18b5d05b20b2442c82ab16b2081c8f5802916d20f3c5b68069080248c242cc1e103c6216442a8028ab170aac5ac5589841207840f19589049e09d457f80450052149c116558983c607848f58b690ad60824ac28029079e149c5b6822d0802112c13d859b16922bfc3b6803300ba1b3c0489587822e4662ac2c1e303c247ac5b48045009e) (ReplayFast.packedGroup 6 0x2dc24c8cb0d18622644980812516a94c0638e85eb186209d427884e709da4c04ae5944f27061e1469d544f805a09d402e945d0122513c63f55cb96b22db4a2ec05d28b94c0638e85eb186209d40f081e323d6572c5b48b8116da00cc997805d2601572e0f181e123d609d4ae68d1b1a7615bcae555cd83c607848f582750ad630e4ae5c02d26e61db436795c98122017461e49918e3a17ac4c88c30ab8f047c0928b489323077c1b681dd06c6078c8e8859105b20454ad98990ab8b05148cc55c3964a2ce42228b28ab7f01a49185417894246ca68bc26928c92cf661881e103c62cf468b8aff164247ac588826928ca477c3b381e303c247ac58893b984d2167a68bcc3104ea345c5b4859f024a00b413a87670eda477c367946523f2024463581b700ba016c6748d0728b2325268bcc3104ea07840ee81e323d6345c5ac85450062167c3b3876d23be1b3c10c9583060a068c0d681b316a22d3402892849a2f4ee40f181e123d609d49d7802d03c2077c8fc81a3035a345a9dcc275282e519259ecb3d18614ede02e83ee967b2cf413a93b900660f6a59ed3b70a862bfc58e80392b7e093c134825d16222c54ae1874b244a2c1ca348b3cab8747045a0856d0e7556feadf85690ad615b42b88b3916822c548e091bf292a09e41628b031622046c1549234ab7f00e42a193dea76f150c13993b70b3a1d9c3b6874f0d9e56fc57f95c180720f629dbc273276e15c42b7827303c2078c3a791df0e96167c3b686cf2b7e2bfc5928b15160e52c41048b11009e0f3c01455bf806606dc8fc9582ab7b095c631542b8eb60694a1555bb83c2077c2518198ab73150c2a28cc100a6318aadbc56d0b3956d62ae95b188660f92ad4c41326fd566602e826b2b31232666683cf198a0f3427384ed0cb6193c2418ce10966123c464559d84be56660db8092a5fb07840f192fcab132e842258cd8ab0f112c5d04a7194e23312ac2c52b0ba156062fa871ca91f33142228cc894e333242238ba0931b1bec04649899312085a38ec71d1861242609489088e3b1c74626485980b20694046480b8166046c061471d86b60db415f880b0e3a21645868a71008e0ab44c651ab8b1656041244d47987a10046244c7b814224240948c4094e300ac2788aff008e0114021844116d231ec5ac8d4716f246ac32c84ed090a29c28d5cb4d16b20d6c1b484ed170a0ca424495849a8f1524134874d23be1d9c9b08b6d08024a0242ccb550e3a202c015812510b2351c02e91ab24ea2ee466a82c505a6329412d857d047250cc383840323be344c10b805318ed49d602e853f04ea103ca4751ab824a0ab401580b324ea46ac689805318ee099c10b932b8dfa1b5406051ab824a100c8d552758a7e09d4207856f24e9351e0159361024a0ab469982751a8e1c1c38c82f7058a33545d69375265632626a3c53f09e2078427384ed03c61d3c8ef8217270647ac683841b07b1262638086cf23f12166156871d101600ac1ad836d057e07741b48859041e152c13395872b12351c02e9499080610246858d5b00a20ca45f1830f1311351e278843f2b0e0494156807f06b60db415f8909027e522c69f85ed0cf2351aac4c5ef0e39561e133854b28461bf436a8125055a00ac0618005293217bc09282ad00fe0d6c1b682bf09e210fc484813f29161964641cc831a56107c6974c83881210346a548598e3a0ab41ad836d057e07840f188592b0e320c8f5898c990701fc146865b2b12320aac6c7350121561e42c82ad00fe1c741ad836d057e13c4ac395a10bde10fc50555898cf217b46455587855a202c1ad836d057e13c40f084ed03c647ac02785590882561cac4822b091229c2ac4c2ad1922096c5055587855a09c450548598e3a21645bec1e303be0b4c08a48598e3a0494156807f0bde0d6c1b682bf09e210fc09f89088e3b202c009801506b60db415f84f109ce0d8c276879510b20b6438e824f2b0e099c13a827116fa0da42768b5916f22d942ac8585238256325bec4f11016139c276879506da0d8c42c82d90e3a093cac3826704ea09c4ac4844106b60afc5be4777ab3a1ddaac6c53b0456184aac4c013002a0da4276805318ee566463355878e3a093c1b6836310b20b6427384f109da1e544058013002a0da4ac4958d07aa561c134826516622c74accc5850aae470429d865b0c255636ac48aff055a0d6c1b682bf131b13c40ee8441131956261b6836310b20b746289589026e17fc8ee8c41088a30f2ac4c1e303be0db41b18859021a0b72ac2c30f14b51c761b6836310b20b74162880b06b60afc0f181df0e3a562401595852b1a2bfc023804516d231ec5ac854905ee485cac7d1df0e31563615682f70e321dc48ef931d042e561eac38053008e2c42ac3cb21008a31aaac2c4f117022ce415680470882282c05089088e3b0db41b1885905b20b74162880b00561c7463d95850a96485c37e871b05ee0db41b1958705b91c761b6836310b20b6416e880b06b60afc27881e103c6077c8f584410e3a562608b810c8e3b013c0f181e123d60b1401581df2b1a5664ac4958f055a0bdc38c871d0ee21b3c98e808d17b6068c0d295a5a5463022ac7cb690806563aac4c1e303c247ac04886c90d961d3c38d82f7055a2da45a6854928fa48945ba8b852b1219645bc5599858a2e0468d82ad1416)))) (q (q (ReplayFast.packedGroup 6 0x50cc5d2422b805a30c46c9871d0182575c5988553054e0aa44d386c90d8e1d3c90e8d872912179c115824f050e33b402e94168457078c0f091eb1b1e11146768d070456489469f4d8f9a3633f4912822b1b1d522627884e709da4e0c633805d29120a048fe91c117f61d6c643548980ba5684aec4d87934e1b1c08986c918620aa46c9871d0182575c59882711b0e522422294172bb7179c63f55d998be111c2be94331731505e222874f005a13c40f081dd09ce13b40f191eb087a179c68d83d90a26111c8f39433282e32b2a44c2a909e207840ee81e318de47ac21e85e71a764af464c941784fa25fa6c3cc3104e2364c98080c12bae2cc427881e103c6017402d8c9918de47ac13e843d2911269e61882a9054e364c98080c12bae2cc44d3805d00b6016464c8c6f181a09f4acb91fd009e33b45ef8271036202524d3cc31055200b46c993010182575c5988091011e096c13889a7193231bc67691fd288e30340d28bde934f30c412d82a903c2078c2228447134e47ac62f8c7f1b0e0b4c5cc49a79b2613c44d34b3189e207840ee81e316f22cc46a78d33081257641549416abb32de45988d4f1a664c0420484f103c207740f195d9282f505c63b55d980ba102401681e303be099c2228091293235e436485130d6a202c5dc9433022a0b4c65255d78182477462455d599d206dc68755d38c9e12daae7c55306d213b42da853b0cb6193c30955c78bce2e02abac091248a4af2a5ec5e70e3951960288be2a8af2f8c0d88cf0a5ff016c97f92bca7f3355c20a8d1aa40b317c1548a6c9d1304ec47a4d938182560462441cd83c207740278319039a05d26b5ccad1932112c5ce4d2785b233525e7c02d00662da2590cc39080630f258ac55129312c0e133827118cd2bfe57f840d0806343a57fcd07083234ba4c8c031005a2d623dac04f2ae9030638e80c10bd61ed243cd36110f2106c2078d9290f32c942008b208f6b03044c88c3103c2078c4bc91eb0f6a2bfc5888b29055200dc1349465080e1bf459286d52916202c58147b586b60db40f181e1132225e48f582b9018230c40ef842304ea108420793011a962dc47448f931a56080c154946529164dc437c8701027e2ec425186cf0f6a239c059805718224fe4a5340c1932207840f180c110f247ac4bcc9790836108468549799652104c59048798182264461881e303be21e457f8b3916222ca4154826928ca04a437e871b19520bdc58182c5028a042a43cc1e103c6108c13a841b0842103c9808d0b1a962dc47448d571f2634ac1e682a928ca1bf4380871b0d9e0bdc1648c9d0412515c0148c1100a2147642c8be281832644618871d0a3a21e4211841b081e03045ba8b5916d22db4018855d086652f41f091cd169a11ecae38b49170a015ca3a81a3034a573a060cb0718a2473413a8b15018231cc4bc8bb4962b31ac4bc8ba88183473413a95b500a203045e78b8d12f30aa4a32958f195103061b68363239a0b7413a859303ba03041548b99059635ac4bc40c1824a00b413a8b150d6a477c68b8b990166030258ac125005a1b2438c885919520bdc5c894572b652c1e13a84f109ce13b49c18d3b0a8a51942b593e890f314746188aff16722c442b5854504d24fa4a32451d932230c41b681e106c6078c8f5887915fe2ce4590856b0802105c5928b2d239a2c0c16e851d049e0974a168b148a3b078c0f08207079e00a40278b07016647ac59080390a860f2494983f523a62d04585848d00be052428e859890f3078c0f091eb040e30c438e836d09ce0d8c21182750836103c6878b691a36341c0168125079e00a40278bdb239a0b745d480b300ae0b2c2fb868f1a4e0f3c94983f51a46302433f8859029221ec43c9204a39b0db41b181e303be04548e6832aab9b1b24046544f88962ea29e8c05700b22ed48ed8b909b274d846834d6ba3860a4259ed5bb181126466188b0d04ea2cf438e81e303be2644980944f005a35ac6c993d10ade0174a2e8f93088a111c63f8b99286604541698c5ea7a309d427884e709da4e0ca49878500b6015c69d8c9927a22eb2ac1cd0728ba31aa6c9c4f103c2078c8f589a7887a07744d34d6b961a1c746188b3d1322513c27881e103ba078c6c98d6b18e6505e8f5843d134d35ae13a94930f0a016c02b8d6b19422df45da4d938e3a30c459e8b0d1322513c98095831852264438e8c31161a2cf4a2795cd2602560c1e7827503c2078c10391eb0052013c6c98d1b17b6505c8fa55d18a661742a0bc02d0ece1db43a786cf23f221640d195bb2ba1364e1e7802d04ea364c3b3876d0e9e1b3cae993a923f221640d195bb1821364e99793730ad215b4a0b8d92ab9b4c0413a93af2b99574e0f081e3040e47ac014804f17c64ea45ed55d183c2078c5fd8c1123d64ea460455cd805a47e499e80910346016c02c95bb17fe2df45c85583805a09d4154946529261bf4380805700b21c6c36782f723f20b140d195bb19aa2e42a27d30104ea2dd4a2795cd16b200c4ac186cf0eda09d42cf5583ab0602440d180592b9d573613a944f079e07840f182070abe47ac0148b690056013c5a695cd2b0621640d195cfab762d42ae6c6c90d9e1d3c3b69225265e4dcc5c28b810ada15c42da8b8916ba182c924544f83c2078c5b695cb0ade01748f58b690066566a980c12b024a) (ReplayFast.packedGroup 6 0x82490287c91a16150c5b884f1087a30c41b681e106b6078c127827f04f633c415c93cf1f2652ac8ef876718f600a41e78d2b11c7100497c47c989e203041158209240a10f4618836d03c20d6c0ee81e316aa04a43e4824f050609ec15c91ab079e00a405089311212104c58a88e2921331dc1548908a35746ac6898c771a6600e41548551242e0ff48e1d1a507b146ae27884e709da2da48d593a926fe1cf42b786bd1a2e4e0a8d5cd0718d615bc59ad3ef1a2d1f26060822b0412481459a91ab0f922da620384131a0d1f260f181e1045608245b480291862269c82c8b55025213c40609205087a05043e44b69a35630c459a871d045603041049205134e179c82c8b5506da0d6c02282b916d24ea439e86bd1a2e2e642238c6ea35708ac8d589a696d3011458a948914112cd638e822b09e203041049205087a269c2f3905918622d541b681e106b6078c5b483cf0052011415c8c7705522cd25b4cbb9088e34ca4d3c0c1045608249028c312562269c127827b297a470c5ac8b7917022da401f854508264de499751c3986203041158209240a4ac44d3824f04f652f48e19465282e29d2a32c4f1186203041158209240a10f495889a706b60db413d82b9049e52f48e19464a97b2dc46858d571a9e3e4ca58856b0a864fa24d3cc41018208ac10481e103c6269c0228029079e4c024d3cc31018208ac95889a7041248141b6835b0572470c278843d28c95226689826918d5519669f8a6d07fa104c6994d3f9a7e341a4d3c2a728ae269c9e75457808a565aa15cb79055231da4d3c9a70e9229d24d3c3eb134e505e154844518fd4f3e5b882a91f252c5658a8b68a5630db41b1822b0b0a0304141824905ba4ac4980cc41187a4b5e2228c509b0f316c1d68c34964b30a41328c34845708ac693822b164a522c61e4a7589e2139c2768b6d05524e0a115cb2514ea31040608c310e3a361c11595b30bce285c01b82a91b1e345c37e87010daa478496b93a92b594b5e4058bad008e357a6c7cbb9058e329250bcc5f058e2e62115cc311b0e0d8c1b682d7164a0d6c53a82b9045614c442a82a923a231ba115cc411862361c094836306da0b5c592835b14ea0ae406081e103c648146c7822b0052285cacf8d93055231ac2098c769b27240c0508a00942f13c427384ed142e47746c9520583c2078c1e680470051363e6208c311b0e04a41b1836d05ae2c941ad8a750572030427881e103c610f41158029240a363a6c9cd9319314816acf84f109ce13b48ee92051b2709449c14d8f9262028450a4d8786c60db416b8b2514ea31040608c3116da2d745a48b5904a2048c1638a171abf4bf48e84a1789e2011c21e89150142285a592cb251882111c5ca4d5b888e2e62592cb2506b60db453a82b918820304618871d09e2356c69394bd1abe10f46c3840707fa344a6c3d59f0252361c49880a11475361e0f081e31b0e00a26afc1e103c6011c0148d5f1b0f218c1548c289abf0d6c1b48407080a545463b8d6508f611f41548d7d17d20ca4187885a9a4f0db41b18d269ab70fac5ae8b591ab62de42f389a69ab709442be806903c6077c20394910eca044c96b8238964b0d6c1b68a7505723104618871d079a00545928b6916ba2d64aca83fd0afa00fc2228b810bce2de4598d3cf26e52c961ad836d14ea0ae427883cd087a00546208c312b4656bc58ac2a918d529d662081e303c247ac278843d040e030402280290456078c0f08207008a00a48f595af187108ae1e78c3c818b081c022802881830db41b181e303be364caeb80c51a5608ac6ab80c105b204542258bb08183364c0628b292bae34ac02e8a7518624c045b880c116620db40f0835b03c608245928d8705723e4c1548d5b050233c46af8d8f00520f3468584031629363e02e8d8f00a2100c6854d5f99e22f8ca2b898d931a51da6adcf93055234ac592820903c2139c27681e3105600a46ad91fd238212f46088d5f092a28326adcf93055234ac02e835b06d233c46c78c830cb2356c19193198616280a6c7c2a901225264364855123be342ca3b94649b0f30c46c980c12bae2cc42c2822b06da0d8c13e82492b8a0b72592c05d03c2078c127826704e23e4c67891eb288e47f48e08d0b17c630446af84032855269e4d38b6c94eb07840f1899123d62f3a4c5c6b50185031606295d7164a08ac2228b38845730c438e80c11b26575c2f38b30818b1c7461880c11b26575c59884f103c2139c27681e3260208ac204841516da341c8f5938304ce0aa4062898b0bce34ea4c5c1e303be32a417b92d71759031601687190d6a0312115cc311b260304aeb8b310456262c5b649a7888a2e024c5c71d0d971114ae3422b84561b2c1ad836d041e0ae40ee898a8d9730c46c980c12bae2cc438e84f109ce13b43659383088a576a365c22b005a30c46c993010e3a0304aeb8b3109e207840f191eb087a1b2c4d3824f04fa326402d80910d921b1c35a811310164af453a49a79476096c9fe8c988d9701746c981e303c247ac115802d18624c0406095d716621c744d382710122111436486cb0d6a1c6c4058d8714eb09f453a4d8789e2364c21e8c3103c6077c47f9319027d269e01689a727fa11142238a758bce13c41b684e706c613b40f181df05b229d269fc4451a35269e02e824f04fa0a1c64884470afa)) (q (ReplayFast.packedGroup 6 0x112c2238cd9126317ac66445b18b6233441378c628b6309d41338c76818b031458642478bce031458682470b6233641388cfc8b63031412785b111922c3412380c115fa01f45768075089624c2576ccc504e233b2498cba504e22e82123c64f0b62093c46480c1018a2c345768ce104e2096c6818cb5126216141234aed95da0d8c273857f0d2216c4127855311920304006822f018a2c342c28afd0636511c2bf94bd0b0613b43328661090e5454ac08aff0cfe2b2a576c5b1049e2324060800d280a154c117801d040e0da42768b0306362bb2123c36d06c601d416e82469607093c2a985b111920304006822f003a0314586820706da0d8c1b484ed15fa01d412382dd0b6a14ec30e861295fb2bf46338c8c95fb096c12f8cbc95db184ca9148c98096350a2d8c0c528ae16c458c8b1104ca2c748fe80c504ca2c743308b451616139c1b184ed0cca193c25b8b2d16821a3424985f50bce142459c867f15f916c6062945709ce13b42d88c63160647f45fd86610cca193c25b8c73190e124c63984e70bea3e4c284841f15d916c6127826b04ce32f44648cdd0cc216c266ec36d06c64d24a8591c08b630d8c27388c90d1e339466c91fd1806080c2c282090aa60da42768ce12886196c2b9867f198a12f466e861307961254304854f0b6123262c282092b9e199446445b1a52223442d8853aa8af56846468c6304aa2c629bfd3cf16514c7e08a813ca35701448d546bb8d764c7a902c871270546c60de80a69a87157c15b822c964b4be49bf844b1aad03166a18c2d00de03141278c310182515c5924d43818a30d412c8c30818b093c27384ed29de068c0e781c31a86031410491c1240a12dc9fe91b10fe22fdc61e8c4518ae567e03386b6983f10dc92e40c5a9de070c0e784e709da307c06295d3271103166a18c1f079e0314acf4c1f9a86307caf3d199256304cc0604c1fa9de4ac40e184e709da073c25a836d06c6193c2f38c1e9a8753bc0e181cf00d601bc03892b109ce13b425a836d06c624c43278c1f85c2307c6b595e7175a350c69d8d2f059a124c54355e786c6139c3488c5108962ed42488a870bae2b5a60fcb91183e3032a77d4ef2bd201ac037807100da2ffc6018b91181a0974af355e9a9de07840ef819717ed515e15b9456abcf30644988c1f8896307aa77d4ef2bc7003402080c0ab7b01acade54efa9de578c12780ad02fe139c276806b00de01c4acf89310c9e12f475795bd04a232749bf8b9cab7b33249bf8ba0ab3f567c66895bd191953beaf1824f0abe08b415b824f29dd5796060806b00e229c2a77c36d06b653bc05755e3abc604e4060806f0bea4ac2af1c24f015d1b862a7830f0dc157863328324abbf576c99e55dd84b60b1c0d594a72bb7491411a55d9809a10d492e55d78272010405555cb83c2078c104807d0051571e2a8803f247348e490b55c584ee06ac04a55b184aa0242062c1e103c60312ad7c319090d56b626983f2ab470954210857128b5566e2238c3c99ab01dc66a55978a7e098c2cd559592f2566c685558f9992355c95e8c9cab03339412d8cb8a97b336412d8caca9131e7c1d95465828a0442a16ccd1081e3312a0bc41b0846343a9f7ca1501f226ea9e7d37f25f14ea603e942ca6ff112498dc4471a754be627884e709da2ec48f3844517594b26260818318294ac66188c4904ba30b28d5c1e103ba4b226c9cd93191a09d46524d9384b6098c6684d53845624042f484e70a1d351e0ef88e509e20db4273836309da0b7447a80f917422ec48f395b3088a01f45d64d37ab962de2648cd172b1e0bda645c0f9136531ee1638a0098cf09c46484931803600742bf95ce8fe70b2498d92bc8f930964508400b8016055238ec63909651c5e20687168e0b06b4248873e845703046188b55023604945ca806b16190306115871d06b60db40608705008a0ae42f589090f92093c618836316aa314449882dd05b2473414189a70fe524c60228c29055234dc5ca811b0596364a3f9cc4916aa30a43c28c508fe31fcc3f88401082e34ba3f9cd071a26102c68747f1926234ca382c71d045617d45aa81e303c21fc401483cf0e3a030411589090f9230c41ad83630e0a17ac2fb87f304fe09ec1de8c7b162a29d41548c7718ce322c2008cf1875a225a63dcd8710c121c663f844b17311fce1b681dd06c60b6469b95b30fe51c165aa81e303c21fc401483cf0e3a030411589090f92093c618836d06b60d8c15382b904f621c43828d070bd60b6468d8d37289d21c62f583cf1a660db41b182d91af234dc2258bb88e0b0f3c1b683630bd60b6469b95b310e2100464c8bad1a764dd43828ca88fe31c74060822b18620db40ee8363041217ac16c8d372b661fc2484c55d008e56c23e4c9090f9208ac0608c3106da0d6c63d820704120ae4acf8829162a33c41548d5304122d741b1957b16920b1c4164cf18a62081c8e891ab107d31ee678835b06da030463d8045057224243e48c3125622d5461c82a91a2e1bf438d8a091a8e4d848e68c5119522e52958c045185133c60608c7b008a24246188269185131ee4848c3103c607840148c7b04ba33c28d5c40118dd33c697e92e7185931ee1e787c91082269e6a38c3892630ffc6b2490998921f26ac0822b8e3a269c3e4822b0bce353a115c22b134e162c97380c10456) (q (ReplayFast.packedGroup 6 0x12c68382a718de4cbc8f2874c830b03ec06281e103be06141048b0715fa34ec2b58835265e1db43678091012a015402c81a3032e303241ac0c5189a07840f18d07079a0134014883500aa516a57ec0c5189a07740f1805d01221b24367874f23be1db45a28b4907b6346c57e84390e9a0a9c0764b49809a012c68d943918fd2d160628c4d08961114997945d168a01340259582968b2c2c0ee81e31366039c076813516230adc7c94b0b886e10e46854b078412031462681e103ba078c015803300622bf441a844b136601d401483cd2b060adc0768437088a342a41ac4f103ba139c27681e3270620d46834afd83ba078c68d883518fd26ce0ee81e3175220d45cc4991805626420e6c1352331061607d836d06c60b640c28cc519b2112c0e68ba0932300cc0188cc118c620d621c86ad856e03b20e6c1df291e04d40884185830a03ec628805b018a31340ee81e3257a48c43f9870d0a860a9c3678091005603b421b84391a7e342a0c2c0fb018a31340ee81e3193232b4a2e8c5f056e012c0768437088a327207dc0c5189a0304115800d00aa073407d8075030a1ab441a8b5d193232b4016844501223274367876d2b6a2d0241ac0c5018203ec03a8185189a0734356883500e601541158571136600b45b08b6d16a226445c095bf246615045b28645170926ce0608055018a15c41159481012120d60608055045633445bc8ca51af200b4aba46ad8182003458386ad162234ca356c40f0d59061662685b5018203ec0398075039a0154006822b018a17ac4d98afd030a20d41628b45018a08ac0608055039a03ec03a8073030a2c2c5bc8b5d132215bc9ec860b02262e143b293aa9617030402a822b018a00b404886c70226030407d807500aa31249ec8c2c95fb030407d8075039a006c00e807f018a31340ee853b0abe2c1c148897c936731342f580c50b0e26cc6998b6d19323034695802d08422c2a4d9c0c5189a264401689b31622329460c875d1b0126ce207945e93232de45a88b5d1712103c3ae483581f631342f5807f03be51920c2cd3316da34ac016842128bd03ee0e680fb030a34cc5d680c516da3134356933d0d9e1db4062859e8daf460447e823f12251ab62108d2b08362c0c6834185830a3134356802d1692112c2238b810bd62dc2356c0c1081e015411580c528bd16c62be877a830b2ee457e8c4c81f70734060805504560314626836d06c6077c9258991160e024436486c723be48745aa83cb0b620b1416b8079047e03ec6688c7716f22ee460c820329320aa405986b30a2626cc0c283ee81f70f2c11580c100aa03144c880910d8e1b5c90e856f07de2fa45cc8b5917f602cc07d8185106a1ab25f4c22b018a51725aacd33198a29d43a68c6e8b6316c411580c516aa2fa4a2e887097d3031462685eb28ba356c7c94b55818201fc148824300f208ac02a80c5132231340e68b0701221b1c90e86c923be006c6688c7716f22ee460c94b12932112c3ad8d130a9e35e46c093b11af92c1e060800d285a2c1c5a2c40f16232d542048d4e960f34cc5b684211a5617ac58345b1a4960734060800d00fe031462681df162216c45968b4516aa29d45d68c8b14012d5620784032b6a344a5a2c0c5045607342d884f109ce01fc2768e89240a2cb492580c100aa08ac0ef8d3729260aa46458bb8965b562466245b180fe16c258ac5eb18992c4611580c1018a2c5462641cd8456030403f80c5189a01f403b81cd05222c4458ac13f1aa6351a588c07f018201f40e6829106c601dc1b682d700aa00340628c4d0bd656d45888ca518be32345ae8b1519292c460608055162233646bc8c7f1702346c58ac41b29252c464c8924b018201541158b110e1a1b3c0488b2d059a280458e8b15083650aa58eccd108363302588c577257a08e4576c2cd17410736060807700fa01ec02a822b00fe03146268aed052a2c442f58b03039a33646608c8d174233445b0841b2869073606281cd163a2f045dc8b9d27462ea258ecb1d0d8e1b3c089876d16821df4a208d7896833294656932f192907360628c4d16062f3c5968b410836505c64a8c09039a1df45ed870d0d9e21625a0cbcf183232946c78d1308322d02596cbb908362ea2588c07f018201f4576829500ee01ec02a800d04562c445968b45177210845d84b4580fe03146268b45084225e42118c1116e23274a8a8d4b005a0b1c23e939917c61b1c42c4b4596f230646528d8f1a9e00b420f8b41a732359436381cd10b22fa2596c07700fa01540628b2d16f22ee46528d8f2bbd2ce65d88c9d163a0b1caed4b2d80ee01ec03e8055018a2cb45ce8b91169200b4585cb0b01212cb603e80c5163a1b1c089937518592c7699e8b549623030403b807d00f603146468ba119a22d846018cc908424cf4585c6c702264aa2576c0c100ee08ac03f80c516163344588813f15da351a588cb61018201dc5d0807d191a015403f80c5189a2c44a1a8aed19b12c4620d8b0319812c2e060836300ee0db403e82d7045601fc0628aed2b663a22581c43323c52bb606080770b63031462685eb027e354a123cc9d058e2ec2062cc4d049e091c0628d930b622324060807d049e091c06285b1119203046c9807515da09d45dc8d3315fb112c2238d790bd6353a576c247018a364c12785b11192030403a8cc51742) (ReplayFast.packedGroup 6 0x346c8e682dd1752047c0e692ff235e32520e6c1a3034a2cf20c2c3cf018a31340ee81e32b96307c0768c95026a0a9c15b8571175231ac3bd80310e621d3206bcc4901f601fc62681dd03c6035c1e785a1039a00ac0198031005e572c585818501da285c58841cd8b42035c07d8c4d039a0f6c3be8931189a0f3cae5804d0bd6342a3bec0fb01ae16840e683db079e03143be95cb009a01240258cc11662045c08f919917511df607d80d70b4207341ed80c5189a07840f1877d23d6285c7c98d57199232742a28b068efb32544d9805b19822ea408f877d0121285e2ae878e8efb3304ad98b4087b7313458580c5001a015403e807724ba1df408b95b501223254a418ba8839b168406b80fb018a31340ee81e307aa0f6c0e6800d00aa01dc3be84370bd6307c0768117054e0adc04895c718c6285c5a0477d99921df464e41cd87b6168462681cd126317ac64e805b126203142b88b1528661df65d8811f2b561df2498c931189907361ed854307aa168406b83cf01f601fc062836d06c60b640e68c8d1992336402d8b4900960a448e68aed14292d266268437018a07840ee81e3183e00a40768117040e0a9cae38c62839b26ccad981cd00ae2d045a2c11f01212d0636386cf02261db49ec8b40839b2e740e68b0780b648c24d9c07f01e246640e68117026a15ac64e805b2b290f6e2d080d7079e03ec03e95cb00920f6c08b8c31023e26cc8cc8b8c9367264403e80c5023e07342b5937a932301f49b04741823e2ec21edc0fb01ae0f3cae580490a8616840628c4d26f20f6c5f1932f0bd62fba1edc0c501ae0f3cae580fb0096150c9bc807d0b4201fc62681dd13221b243a791df07b61d045be8b151f261d34153946c8e8301f41b683630e820b748d7474181e21d024c8c54326f2164403e8091012a015c0d993d116fa1d0699781cd89e2139c27691e7039a355a2d0c0d701f603142d08741001a0134024804b132226cc5838b7d1662150c9bc859e9663077c6358bdb0a8a346c2b5859b0eda1b3c04a885903465692583c00d009a26cc0258049079e03146268b3118d62f6c5d4854500ae024436486cf23be1db410c859b061e15b42b58d1f1a462c1c68d4b31801a26cc062921303be1cf43688091012a015c02c81a325462e42583c5b50c16156c92449b383be045c095812124ae2e824c8c741001a264408b812b0242472a4c8c0fb0e82012400685a101ae03144c88091012a016c02c81a317a62ffcadd81b31941264607d87410096013400985a101ae0314367876d132226cc02d95a293671b3c3b686c90e9e0f3c0628c4d192a2d042da8589244a4dcc658856d0ab632d4305853a932331ac62f854329091d062d080d7079e03ec0628c4d03c2078cae5874108722cc44c88b0701221b24363874f02262d149098c6b192a081c3be802900ee26ca583c1e103c6015402d8029040e317a4c8c0fb0b421d0459880d7079e572c0628b0713212cc662681dd03c6045c09580e5166246945a24b07989a10e406286c90d9e1d3c3b69213292232523a0c0d7079e572c2d080fb018a07740f180ed24ba0a9c08b87410e9a1c043678991812220d602d8c2c8e83497408b8c4d03c6077407682b7079e572c0628c6318be016c2b880910d8e1b3c089876d0efa4f649b987408b43035c1e780fb00fe031462681dd03c600ac0198031005e2644ae5812b030a10e407682a7056e317c2d092350e8326cc1628cd4830b31ac5ed855f11920adc11883190529035e07d8c4d030a20d406b802b006600c43a08afd887230e23a0c1dd03c603b415b92f518d5035e0628c4d03ba078c06b874115fa045c0738c1f01ca0f6c15382b70e7a2c1c7c94afd8e82035c0628c4d15fa017404886c90e9e2d241edc3db16152d26062805d01221b248ef8c4d03ba078c07682a7056e1d342f58f9295fb031462681dd03c634ac21b8c1f026a03b45d682a7056e015c63780910df61d323a0c0c502561d0436495c88e831d3c3a0921318711d0697a8c4c81af3134062800d009a01240258b4915fa035c3a0874f07b6341c5858c6b025651725a4c04b0092003406282a701aa1d048ef874d18511d065a481e103be1b243a080910126047c0d18c3d0ade0fbc246919903322e340d28b909693078c0ef805d00b6015c64c8bad05a6042a57ec04b009a03140ee81df01d6045c57e86c90122025402e805903464a8c6064afd818a2bf4ac14835818a31340ee81e3198a017441a899101221b24367874f23be1db45988b4501da56e49404b45886e10e4664921319812cc60628c4d054e0adc3a68c62932307740f18990906b31340ee81e3022e20d4015803301ce10e46604835822e031462681dd03c620d40738c1f01ca10e466482a7056e33049098c630e7a2c1e35e874c906b045c06281dd009a012cadc8cc118c620d407582a723861d3241ac04d198215bc0628c4d086e2cc4664418581f631340c28117106a331466c8b4500562c1a5a2ccd9183e523a583c0c5189a0774026804b1982318c2228cc9086e03ac153874d0e0247841ed4835822e313427884e709da047c0958835160e479c6ab8c1f001a4662583c56f018a31340ee8b0716164974075802b009a012c1538c6b0a8a4ffa583c0c500664d449974afd8e9e0f6a41ac0c5189a077469d8d2b086e307caec80eb0056))))) (q (q (q (ReplayFast.packedGroup 6 0x12d462681df1b1e1d043bd88fd013a23ba3bdcbff058e2e423a0c7f11212091c203841d1a5d1b2e03884e709da01b425a81df122623d448c88e9013a4b2446d451d89e2030403884e709da039403684b506c601bc1b6806b05ae08ac0628c4d0bce1474ad986cb051223d228ec0710a391b2e060807100d60d8c037836d05ae08acad986cb122624641f68a7489e33134af184f08daf154401f877a81cb1d0407280712bc6357a07dc0a90156073c14740e581ae2c3407d80e5187a310422395e71729039607d95e310d60314626836d06b60d8c1b481df00de01ac16b86d701ca32646958bad26ea0b1c091870912621c6c5b482f70aba4ad491392f5054e29d423e822d04620a1419240e580d62e54062886b01f61b5c1b1806f06da01ac16b806d00aa578c62681dd03c6077c4bc93ef1262026c115812325ea039441a8d0b054e3e4c2a1877c92f30f2c0628c4d0802101c6858c9d1822157491392f5040a4dd423e8b710e0e4e3c5f14931a7de026c438d18112251b5e0358a7081f7578c43580fb189a0db41b189090d5a1b5c060806f00d60b5c4988871186124c60358b9490e301bc4d38c2d281a0b1c04d891290d703ec624483583ba078c15b80e48efb00fc4bc477ba44a0c3ca004247848e33223a0c0d716191b2e115836d06b6240c47a828905711ab609c8c1e8b4300fc2a892168a3b331466c806b2b0d03ee2d18c4d0bce17cc2fa80d7018a03ec06085a10a3a13c402095c28b43349c5968d2706da0d8c16c80c103c20d6c0f195c32b6601041e085a10516361c435886d005116860f081e3105a20c4014451dab8603041b6836302660a0c16e824881f731342f385f50be6035c062800d01f613c428e806f00ea4dfa28ec51d2b7a2c6228ec36d06c60b64ae1806b2b660d6c1b1809b078219946c38a1289e307740f180e50277173c07340fb989a179c1b184f10bea035c1b6822b161a01ac03782d701f6579421e95b3247e245207dc01b001a00741b484ed256a4d943a0957e81af31341b484ed01ae03ec365813b0d5a147410485850bea16841e693652a2a55fc23d87418c9a184a28ecc4d01ae179c62680fb0d9604ec28e86ad95fe56d4641451d989a03ec365813b0d5a0db41b182d91862035c03f80c5160e168497a9311018208ac02a8741027e01cc3bd870d0d9e1474016802f16991dee95e958f0812326228ec51d08122f7c42c8c0c8a3b1474608474183be04449e792f9089634aa36bc117183e08aa356cd3b0806102468d95b51aad04ee61880fb01ae31341e795cb0dae030403b85e72b6604ec03f813f06c60db416b822b121d04ee1e780fb2b961b5c06080771862313406b836306da0b5c2f395b30d96139cada813b192a32b420c8ca10c9a197c3488cb5197219fc545413b818a035c61886cb079e03ecae586d70456030403d8077189a0d8c1b682d70bce56d435685830e8256cc02a84e709da04ec3bd864f096e0fca3bdc77b0832346caea92fe8ef73054aee8cf4827708ac03f835b06c6197c33283bd0276361c488474197522e745e08b9108324bfc0d58bb50cca2e9236bc0d7287a313406b85e70d96313497a8b0727f2310420a844917511b2e62680d70bea1b2c61e86d701f6035c0628c4d079e572c97b87410ef6466408b883518720f3cae581e303c200a4103877d00660244364874f2866144c1ec477b879e03ecae5877b00b6015c5ce477b879e03ecae58c3103c607843a08029040e1b5c06b8c4d25ee03142f3877a8e831b5c06b8c4d25ee0f3c07d95cb1862031402a807b00ee1d042f395b30ef6232414388710066024436486c70e9e044c1ec958f0a2608e45ce8449195921c66048c951a3633a42bb92328ef71d043bd88711a16563c01995aa8ef731fc3bd8d1a90e31df495e870d0d9e0244224803317511df662f8c950ef700c4ac694388daf031407d8c310d96030436b8055003a34acae5807716711b5e060801d045630c407d8c4d01ae01fc1b683630dae572c03b82d7027e244c2f395b28daf030402a822b0d9630c406b80c5189a2db401680910d8e044c2f380551a764af464c8075279d1b2e07d80d7189a1b5c01686ad0ef61b2c5b8477b8dae00c46148c4d01f61b5c01981dd03c60adc57e80ec8d5b00c401981dd03c656d45e78c6b086e1ab236bc05d01f6031462681dd03c61b5c3be877b2b6a10dc60f813501da045c15382b710e2571c498477b8efa1b5c1f58c3101f6035c062877b164a31344d9820903c2078c0ef807524ae00a408b83cd25ae017406280910d921d3c68594391f2526ce13e88c88ef701741b6836303be0b643bd8111022e0244363811313651dee1f592f9279e1dec64e474182561d0250bc01d24a11b5e02e80c5045602443638113018230c406b807f189a179c5838a1707d608ac06081df027e2bb436b92f8960f31342fa80d695db0fac6b595b32935285e03a89b398a24af4616497987b2469490b4931a89e346a43cc18503624abc38040fb989a035c07d877d0bea4c023bec0d70bce31323bdc05b0466047c04886c702264af498d958e8b43168420184151a55168668384091a150f6e0d9896e839b1544a5241858aa2508207dc00d23ba035e03f80c5189a0db41b180fb01ae4bd458e8c49081e108420d8979282e2c2c6838185001a00ac024887917b6) (ReplayFast.packedGroup 6 0xd042d78d79052e01bc05480df008646341b38320a4a31ca43ce94e4a497330464183791d96482c1d7872f0db625a49258ac915120214923524b9982320c90583af0e5e1b6c925524d810a021c520524b94362904043924781ee115c098523f85da2a22919c6951f8906560ca81faa45f4fcc0d48f30a4273ec4905c969066a28c2902d24d0c3132866508ad88f2f13fc1d28796a4031714a1b51f98c4a05b41934b25aa4a187459251e78b9e0af2498c0ef0bb224c28f0c361058105961d284ff02c94736035807303a5319e63387a6a39716bc30151c3886e118a8d2c7290dde31228ccc2f314c5464e2d785fca30b0834685518185360e8c2f089a719ca163c8cb4fa58cee0a7c1b94ecba3062672755c5d30bfd3a2634a8ad89b27063494f4d8f80d602aa6c3c0e303d504be22b812f0de936060c495089ad732546b54d7d8f3e07c26bcc5af04360a3a6b5c1171aa535962678465252934ae0848d2a9abf05bcab44d5b851e01bc14b4d5781e60e540f94d5382223aca6a7c72919ab1bbc66a41659a8605926a5c22524bd351e30486ba9a8745e405a8c8c849301e41244d3f82ba05bc0144cd593d633540f94d3b8f3e0ed269bcb610915328634c89a70c6e178458883a305363284672950d24ae4632699c38f072227523cbc79700ea4eca697c6bf0e521bbc8f7436d86ce0d641b68cdc9a57041c0144d2782b200a2691c1fd2316067268fc96915aa060c4f54d1b85fe184a35dc6bb16ed344e1918325009e08b23c9c2ff0c3a1e4a687c6392401342e17e80289a0f0e1c8c2919105fe14ea681d1ef072a54ca67ec38929ba2ed464642a5871246448c4853b05fe183c1b982a509e533d611f810905b533b60ae802899d30bd41798a0e99cb0b6465c82dc854b109421382a499c33fe47c982571f4932d61db8cb503d133768c893cd06e5336607a8b0699ab03d44f54cd1872227aa666c2ed05e62952662c04b280933061c78a88997b0e446244cb980ea4b9a65ac04901d132c60f483b70092499a656d20b1cfa3edc08e8eb2994b049c73e4ca1874646d264ec0f303e5326614f853a992b03dc07a89d4991b07f48bc8073021d322e3cf83ae990f13fc1d28aed03fa45e431c807326a9320e17a82ed143531fe307853a91df01ac4774c7780de0912639c31106e531be17686be98d70a7ca1b4c678d8a0eca631c39103e5317e1c580e3057d312607a81f2988b1ca41d74c2d8bc217f260fc38929b92e960b6848a964b2e941af8b249833148431e4c15981a17f2608c29b057530362ed85df0a7530261339498963b2c74a824c03807651d2435c40110d51fc601d87f089e309ec27843db88320f6a5ffc25b25fd2fee02d95dc97df15c4acb4be983ba55e25f1c05b2b392f7e2069598931300dc4c44bdb84d2524a17cc25d05f12f4e2b79426979f09f4a174bc1882648ba5dcc05b24652ed6007928297631504adb43638a9e0d8a5d6c4652a9d21660178858975300b48fc4ba5870e54025d0c42326712e7601d94768f0b09a43c24b9984de51725c8c03728712e3603093a09713069c9664a9789b62a5a5c2c0712bad2e06034949a96fb01ecadd4b7988324b8a5bbc03d24492dd60df953696e309749ba4b6d879e4a4a3adc0670eb52da60ee919296cb0e140f3486f8abe21ba5b0c05327e92d7614494ae96b3014c93f4b4987321bbc3ce8b4903e218a40bf84b696ab0e8c2f18241232d2d4627c94ce969b478c97a82b896930e643404b4188b6142259ec37705e60eba59cd0c7035a3d5a598c38b2a212cb611f828f051a179c03582da964b2c6429d867505fe461258ec0d902c92c6612085df232d2c5606d9552923316bc48c4b118bc21a640774b0b96ee2dd42794b0783e652cc098400b816600d40054aff830607c257ec4f90d56143a576c4ff074a1a3254bc4e114eb1894a894a7186c20d542e782be9433123c75549b38d2618024d3c3a30bc21a2a4bcc63725dd24c61d284ff01de1a342ee92ee923303641c5821b0682463414b836701360284190815d24a923be1d2938691b7175c54b486f80960adc118442f885e13ca435c543250200cc9bc48358062151492347f1861e05523bec05b27b11dee3a794708d9701bc14193208d5b117c9b5451d80da052c0de819c89e301bc8e044ed9d8e3b2c12a8da686c70c3c10c4247801a4742072d34d0471035e03981a0818b150c20b92308183035c58684f1018201ac95840c181ca313428e80c100e21b2c62680e50a3a030403880c51a5e2ed46878909088e352a062cc4d01ca13c428e80c100de026c0368071018a24243a040c589ce13b407284b506c60db416b80c50d5a34ac1238c1109222862356cc4d080a10745d68d330bce112469d40c1abc6030497e86ad25ea47443bd8d2f1a561044683477b8ef6343c2028d0a8ef70ffc1fe8d4a8e8330e4365cc4507fe30f228ec4f12bc603940628c4d03c2078c28e80c10d5a2e5462086cb00520f3cacd46cb98622e541b182092af621bc1638c2c8a3b0db4273836309da077c038806f00da026c04c82d7096a28549d2877b180513c607280c5189a0db4273836309da13c4060822b00e201bc035806d05ae12d428e86cb0efa33446628c03199a1d0424889348efb031407284f1018208ac1b1806f06da01ac16b86cb0a3a01c427384ed00da)) (q (ReplayFast.packedGroup 6 0x3aca4d8c00f136151ee0e181fca8ef003c006810ca8eb0114053410b803e00640854c7fa31231fc27943038c220c0aa36c211147151961228c7700f20742a27c163289d361e31294f28de7064403581d883df0e2c6c341b983721bcc0f7545d81e62c1a64ec3971939516e00c817aa8af08447c6544f81c20792a20c35903d550e64378296a85f18d4a1754358c6a18eca92543382ca4ac2a17c63b2afd488e2c6922286f70e6456c435385320dec1a953c9870a4f22a16c5cf18bd50ae290855f1355509e10f82bca5af16ac96b52518c424942a10c349283316bc14a54178042006c085540d803e006408753d98c724f62633c39318cd500623786128f1319bc3c48670a7ff4ffc094812b1b454ffe74f81251cb54fee33a830106e5497692e94ea817302e415f53f9843a028c14b5375a6ea170a9fac20704120a3a9f7c38324c54f6626692b886a30f2c1a853d187262b629e7c4db03ad0c1e147830705294e062c1853a86a301a49c08b80860f0114aab42b186a20c1c15853cd873231229d9c2bb271f012c9bdc559045d4a0e30d925aa4bb18a4337525187be159a926c5851971491e2c0863ca467014c9fd522f954a0cbc55f52138c4214ea8e1c2bf05763b56025941899db008400980e68f2b1e5450b449b89363ee2674c1211bb133460b2925d01d1229e0068176844b48246764165802e0034074412f873207ca084c117025e33444ce83891d9604241a08165044a229c67488c11bb1229e19f810882cb0e848e1410999a204bc1128ecb2426298c4ce8165021216bc91741659daa0e240978cd10742077c45382f3186646444498165159d229e45488a702ca2b8a917c389074245e40fc84fd076e14740ae8295047e0672909cecb1daa08946749212a3874c04084806d03f1353e67680450641334691791c3065a08945318abf19a2353c59e522f867e470e7659233245e1a644ce8389025e491c2f0811703d216bc2fe91c30c0533566688cd4a48f045c90580af1182376a919c12f245e0e8c9bd522f9daa08945318ad9157e0dfc1c982f31a9e4ec2909cfb12417482c55f4ed5825e0e049294ec7967e19e459b4d6b8542033c9c24ce999d235ac5344e1b8ba603c416d46f38dda1bca6b5c2f11471319e633868291a7229c34a88d29abf082c10482d899fb54fc1cc94e899db0c844ba822c999b01ac92b4b6984820b6a477c04900960c9a389c2dd04960b5a097c2251d9604bc389834111dd29ee6f28dd704ae37524d8c00d021d23be08b922f118349344b448bf8d2a27fa389ce1b0676250235fc3770769059660f838903ba460c5b48bb50d7d04be0b28699025d1afe67693e282cb2b640978a89271e0592167c8bf118200a20b9c62502e50a964ba947b06410596544822514f60e5c09786930d4e250435f8a68825f02c40978ecb059e19cc11287130712077408b816509fe0e940778aed0bb217743cb8acf054a26c42d58223052623bc6af80a89363250490949758642158c19246c38ae216620b2c0b1044a25046b5412f81622a44167871303ba045c07b8add15c604bc0b284ff074a33f2097c22512820e240f489f3152202fc09791ee8d7f494435f42cf95b2333438982250162250476389b1053225d416787150d864a0c9238adc9d8f307c53b4ccd844a02c44a08a9124662a724a0cccd12822a424d8d1830e2505ce0b993a293570a3c14b806f237d265676a82af1d8d263e021817692830bb41738a688e27045c38989a51d9625044ca838f044a263c1bf82e7136226ac04393b3279a0ed439786db248d4f363498c86a76726544c782e71ad526c638989a5132a08944c789b112eb1a54ab6471387021a741c08995044a263c4d88713073a4e3c1df4713932a0e5c112898f05320b9c4ba8c9d0dea1c4c16753b187261a541da53a3899a45da941d28312d94e86a3f86f8859f0e5c07b82cea71f1a4cab65173873a45ca9c3c5af0c094dfe26a866ea0d709b4835469d873e1a72900c5d924014dee1c0869ca07713ac2425025a53e376c7d082631f9d386e70d82e705d6283a70dca1b05e229526adc0cd1ab600a26f8cdf12076541c70d4df19be2098c1379024a6eb1dcc3b4535580d601bc16b4c83990628e41758a90862338948388255207d0ad61c38311056937c66f882571bfd4d361ce83be9c0709647014225844a536c55f534989aa12e299ec4011c8123be03688ee9daf38940358ed69ebf3d7c33c8f5c856b0ad41b953399c42389433c8e1c827704ec15c531b83fa01cc8bc5301814e4bf497fc04303d53efe7cf8eb3059a3efa97ec041014d4be69778b1f04e62cca977cb1b197e09dc66952e380da065a96bc5a50a754b3665f8c8f04be2c6a964c36705714ac602080a88d3b1a741df52afa55e09ac12f8f8aa55f375c1298dd4a53f4a7c130825f1bc94a7e7d382771bad4a4e83b8e0f04d640ca941c08715b949fe036819ca4bb00440ce518d873a0eea592c06f25cd0936037824c844b463414d899d03ba0e1c112821b057617342e383411af208241208893164908961128ca185ea28c2112cecb2416328434a8224a45f02bc6ec4225822e3b2c4ce918d05360e1c4b48a31010a307c7d88fc51bb2497418c8663044a3c0c9178fb8a4bb0ae40718af2a497037c15c4ca1822e32848c6d24b043626741c38ecb022e) (q (ReplayFast.packedGroup 6 0x16a4320822b034645243ab822f09e200dca54475783460c140b68f23107205240054467800616a41f283e70c9a191ca2584670eae13c45ae937b01ba1b949f680af1b1e3bac8998a9702462d0448047578006119c2d483e508724c74320864711ee0a9c06e93ed015e45248a281a30a8e0c2c3ab821491ef000c233944b0b520f9c98e86410c9a191c76793ed015e45248998d370616115c47b4ecf88ce16a41f2864701963fd4426c5a907ce0f343208071271202b49d18837236d1b9637490c488cf16a41f28581263a191c23380dd164a2d7427882650d5b094c83844f18dd24142233d3ed26d64204115c2592189000e323800304561014a25900284571934323900a8007191c32685810b524c741f280031d4608ac23390d50d5a2c94847806909e2179c2e7916516ba1fcc154905a89e3191c32685a907ca0f3421f84e3084a2d0427846ad84b20994847940920b513c62d4858109e11a3e4bc937b28261792278c3ed148e213431a853a88cf242435685ef21aa458c847916504b20ab403487f28457045c6c78efb02364352001c5a907ca0f9c2c0864f0c821934323840509e2000c08b936b27ce02bc6c7801b200624242f7842b04560b6c233816d045e02c415e88e91f89119e24393a309c213ac2338c7f286e0d84347863c89e316a41f2864700da4f9c22f900280074c743238ecf1efe06bc24886470c82193c2d490951efe455c98e80030dca3e4c2788ed7210d1b9613290ca8007019c19b87210e3e477c08986e525b6061c8438003281250ec7c95095860a08bc87b4ed784b2432a767c5a907ca01fc98e86470d5a17bc22f93e71b1e3b5c84a844b1d9d3b5e47c82591dae112c86d55a580d602a2ad1c5a90b0210fca7391dd084a18d450b532d805a096c99655a1806256c2acec1ad0922131aacdc05b04b60242927c57d249d4c76323864f1fa91dde01c87772639566687583ff21c5565e88b83ff226556561558214ab1f186428c941cab1b3e3c7d082551bb541ee84083ff20f513a62748482ab13138428450f79f26455c18590f6914f00644535587890613842865049a0a20ffc8245177899645daac2c3a30d15560e2c183f2a38f03e48e3558180ea21d26bcc3411af120d6137883497bf00c45ef4bc184ba2f025dac1dd17694d361c2934c9b03056c6c054e5872e53921b1c03b06c550061809400a7af00c47c9529b80e64f5a2d6c0732535169e2d385aca7f707849fd51859c124612a83c3cf0412541a71ace3508263972abdd38d064134de0b686251a6e47e2a08c4d5236547e61a191f882b30564a0850739c2e09548334e039c0641cc12d8e269c0709c4701557988fa10ea57fc39115fd55d603d91b29cff164429d4e7d9cfa39fc6d281251ced55a602683e4a4b74d9c2594ce999d2496c6d2812b1d7524464889569025636baab4c9111dd9542e87f8e352a163972aabc521236529ae1738a6a94af0bb41798a56aa9f016c9535537803e00440745533829a05da703c25104ce381aa86c2072a19352e1c382bb1a960afa639cdf118e6334c58d92f984c6323a977d2f925dd23be477925ea79f05b49e7552388421e120b0c46902c1544e6ec8fbb04c63e7a30fc2ff0c3d544620d910aa5f34be4138827519f133b667682b8a1ff43fc88c84032269543610582baaa17100472150ff881e106c87f53b186f24ec2a17c3cf0b1a50bc8d955098b820302a08c46d282129461768a50aa0f1644abf45558aaa156419154a5a94a0f8aa82c55707cd367e6cf8e11025238aa414c82905e620eaa52c38902de01340f54ca5a94a32928c2d03920d2095470c502b8a4a574269fc389230a0c9419182071a7d38268158e0904a237da815c26704b640aa146c20705190bf61f280130a75058617e8160a95b157ca56541185fa5042a80c5212b093ea618c8fa8a4b733a408f81231bc1187e30f925a905b20b417288289a4f0124693428d84120a32a79d1272296103c72740ed802603b2a77c55d07c153a60218d27015939fe08f811b1b350476a74811d1cfe04646f0411d823a04846cd54eb80e2011405554e99d7639dc0938da499d33acc6748fb6a11301146c74c73862a31ca11dc065047523b6476908904ae09bc70450899bee098c81548eda0a6397412a908891cf239c47654a5a94a39fc0928de0a94b04a40958d9a994b3edc6528dd8a93314b4238549384a63e32482c2e7151d23a647489049f53478c18d848a9a170e240ee8a4da322342c1b94a1380e2050a503c2cb058e3ea2488c11f0246393a476c9c3139a0b9c476490592222414a528a069223293450982f1122126e616582c7211923a6a4c949291cb23944dc82ed05ea26d2472c8e911da0ba447249b9939a0bac4dc50cf81b607a2473d0cf137e0bb447350cf85ca0bcc4744e91a19e3a441579038a9bb02d402080e8a99f09745c054bd805a049493a54af824a2ffaa52c2e305ce23eaa4dc33511f1524ea49890305de23d2a4cc2f305da0bd45004b399672385a9eac01727a9524e17282e911e5241617582e31209484e30d9212a9230e4c1c889fea91f0afc0279502969311945a44b3da34a2cf2925d289297607aa43cc03310f11bee04986fb242d042e2af823081af042c06b522fa45e28c210ec21d2495520e06f816303d552061d282df033939f673e8dd90232) (ReplayFast.packedGroup 6 0x8d469a44b188a60a241278e73022609ec6538cd3243a19cc0348b81249e4af41628ecf091a127c6bd4235851209ec2298cd3049e39cc0898ca7046a306c2588d7b0aee37f6164823689630fec74b42358cee19cc032941d257a15a411a8dfd1af5114e7398113049e30cc2298ea316e215c49548b9325b608dc60782c929163082229c24f04f6167c3b3874f08a615a42b88e9f1b81114e7398c330cea19cc2298ea31d9e383c2c684b10c79383e90e824f02264af411c82c50cea19cc707863d0b0e314a707c6770ce612341f78e0e9d9f093c739811325c23162751c27b185d3a7e13d83cf008a19dc33a84eb040e380c29d8c970ac6088c6598b7717aa14740de814b09464f12229c45307f63a7a707ce0f1a793a7e13d8e9e88a709ec2298e9f987e01a46174e9d99de01a46494e99993e01a46964e97850a506c1e782890cee19d410385892a5e14ea229c36504f639cc61981130cee0dbc339845305ae2a1474b8b7105921e8c5e14e978cee19cc5cf82cb0f4632ba229c27b049e39cc0898453046e30ba3d1c5890bc9114e13d8c2f05120a1461982c9283603c41f58673159619bc34994e50f461b042294e75837a49ca739c289049e1d942cf8c4a9c1f161c2f24e038cee19d410383cd0aca14ea2a3c54707ad37f616285e49ba736249978d189b8315bc2b88c9a9b6734e44848d2c9b4735a44848d4c9a6f30bc6198b71172d33166518ccf16e22eda64ccd351a2a100c5994a978a8615046904a2380de09fc055490184ba01a407248f78a7e1dba479c2ab242d2136426840108163a62426ce97082e3a6a41cc76f16e120ce030825d058e0392405c06f008a09ec0554795a58a4cda3bcc56122ed1dd61c281ea81cb15c4072475794f609bc1318f8a8eab117c390c5cf0c011c7e019854907b11bee15582670df51af618d8ed48c0f1d0c2488519098e18643c087548a2b01b40219304866f0cdc38f860702261452303c7210e3e1e04089958e800716bc00144ad895a539a278c5190c31129e5c6880b0daa1c22233d20d25b508ae90c808c80071604001800d25ce191c326931d000608ac02880470c0e19043278053064e0134015800d08ce1af42fa85ef057a129c27887571cea39c4712830b0556280a3abc757081a01748b390d51e563a8c0928c028eaf43148408e9d295e451a35ec6070d7a0fec0eb89468d7b1af43ab913b0812453a3abc40d083e44ca35ece651cb6101472646078c0e39940da8dc08c0f06dc0d88f2a89e337f482d840d20a1119e949825f04a637f2115c003001a1604326864704564744212c4f122664424208913a8457000c98e864f0c821934323822b008601142458327084a1d24233860704ca1af2212c00304560114320864f00860c9c326848b001a4c7432384a708ce109435eca2306120c2c7974607a1aa43141ff90b6894f16048e8422b8b02000c006864d0c8e08ac3ab91d10ef1000e2d485810c8e193400184a70d7a17bc320931d0c0e193c3ab8779287a1dd43a483fb05b61e5489290b71c060b2c5084795883200cc84790d517f63e123bcd109083244ea3bacefb08323b823abc5ef263a191c726943d1ce638946d982cb2576383c16d87c88d7b1af471f8e650822396a35ec6bd083e106488b46bda23a10548a744a78c8e19342c086410b524c74001860707ca1af4732913b28860fec8478f8503561d5c25384550356016c12f90d50c02522c77d82c717f608d4018870b20b61c8c969937a8eaf10cc21c85e7229e3a8c86a9165024e00b45ff46bd8b520f94323864d0b02190498e80030c0e1af420f81b7094e10cc21c85e72266432c9ff8e9f22aa510c0168bff210d129e2d483e707ca4c7432786410c8e1d5ca2585ef08be10ac25390c5228a3a748a3802d055a04945ff908126ce09c447988d7057a4f3c9bd44a78b521604a7391dd0c6a129c25687948eaf44cc84a90cb0c020feca21827129163dfc84383371de2016438f82c727311af63238e4d0c8e510c70783fb1ba601942d483e5263a389412c86bd08664bdc2f385cf1b464ffc739953b0fe60aa46fe46bd8c8e383c98e8e2504b20fec6e980650b5239c435e948b0bde36cc72d95a3058e048c11a87090e360bdc15382ab198a37f235ece251c1e1804739878f287a117c1648da31b660b6c08d88f48c0f08ac1e683e50eae10142068e751cb6512cada85ef1b4639c47128e73055a151c2d985c30eea1de43c186bd295637f4103937b045a0c141c38619057e181c64c475784563994204805d229e512cada85ef08be3a8c8b190d522ca0ab4138812511e61fcc22582bd211e3bec372c075289108ae1158e6508064472115c3ff081a38fa001c64d0c8e000c115900b0d1f0ffc7f244f189e244741fe914e89e30fac202959688cf412482d442584a6099483d90688457160432383f71fe9000e2d4931d0c8e0f341f2800308ce08ac22f842516ba1d5c27880712b4650bc372802104ca2132212c45f0b52160432385cf087e180415e8425040e1a3a3abc6470c8245242d4858107ca08ac22f83e7079a4c745ae84f10eae099486247578616153c74e803728761bfc3c186190c0e1d5c8fc80ad0036285cabf8425087d1d5e4198a032afe0abc8a2422b8b520f9c32393ed26d64f9c0578d8f21023bac02a806d1ef24c7410286471d3a)))) (q (q (ReplayFast.packedGroup 6 0x1745c7802d005e2d3c0bf81c1012a068c0ce87470296521c5f241c1822e047c4358b57188e521c0e08be4969f2d3c5c5875b16a52d3e5a7875b290e35825c7c0930122068c0d881ab022e049408f874710d62d3ea438c1290d74f540ce810f02962e3a3a3cb4f23da2d4a3a2c481063e19dc33a8565079a49240298279197e33fc2228cf3290e56d45b394bd19f50c7e2408279049e0c7c4358cea863f093c435831e88ff466c840431f9966348418f81a3036e06c40d58d1117ba302c23f91d8863f32cc6908cc3081e15bc02e824f063e34949db431f8e8e1d14368876d01262ea48fd802f16d634645ee831f10dd34962468cb31a421204207805d049e39cc6058f791a4a4bb46888f7f16d6167c3b686cf012600bc5ee831f27c93dfe20793af17513de633a86731df7163c31e4e7389221d6c68886431a4932ce61d824f210215042079328890330bc11a8481161d23de2008b768d872cac20e8b2e89033bec7bf81130eca12042078f7889033dfc08987650e1a1b3c383874f1df615c4659824f1ce61b0c83d83d5210e120482d8d4d11ee10848fa50878b3251e482446c38d8641ee840907b198542062a1841b25c941ee688905b884645aa361c6c30a7e167c2118b031ad139ce7bf81130eca1c343678efb0ae232cc127865d1ce6166402d853f0a82412466f8d8d08424cb497a8b869ce732cc32e8f7f02261d9477d8571152e39ca828cccb16e24af46ac8d2d29162eca791c05306de0d7479150498a7e15046c68b031ab92e862a183d923365212240c5650cea0c6c313848108f62f5c5d08cce9f0b166c993959a9eff3bec127857100b64d027bcc24f0b3e3bea797c5891a693cae33b836f06ca19cc2c4948b05ae1792791d4872b6a0afa77dccb3050e312a775c6630c093b561538e030aca016c66985891af63b545bd878f1aa204ac3f94ed59c0616246bd82a700b6334c767c1250fe53a7633b8675079e4e02739c24f0b31383e016802f169d025e3b780969b3300b40938090996708d4a0c4bf3a93e1d92551cc9f192e2c0c65548f79a6234446b685891c05114e250863c87f3103c20d8d0885f3359c2078b2e846f12547674235849e09ec142823508a608dc17c94c507f1185e76a8d11082635321fcc3f906ca01141b7867509ca19cc2758dc1096a3a7c31e856507ca161c16c8617198e326c69e8d3105921074696845b1511185e20584071946368c47b92da87f733dc2058cee87f30fe41fd8e0328aa4ad423e861719de326c5f98c0e8c2f0fe41fd847d256a101c707835d06d60c942c38dc106ca192426d83bd0b321d940898617197e324c67f8e9d2579185e96d8c8f18022f546598cbb034e0c341d6895e87f737041fd84011816325c675933f02261d943218a970b310fee6e083fa85f308dc2298235050a09ec144824f05f23704739861715460fee6778c9b181e34241fd933e9547100461d461789ca13ac25e804506ba0dac2b2945507ca4ad423e8325046207bc30b8d05196e30945fa8b891b31185e1ae836b064a185c6038cef092a266a30bcdc10c2e300464d8bd5196612541868aa28c2f185c6118bc9181e15041868609261e4b6a30bd33f0e161c9430b849517e735045c48be08c2f1d8455186310c2e2fca739cdc11d3e39cc698945519de326c6078d4509261d845f084810cd90be611b84e509d60be425b938a9dab105c20e8d0c9d9f0b245434d37988e107462142f9846e114c11a828504f6093c17c8c43186e31645fc8c2f082615b499f8c3b02264ad43b28c550a82166217cc071079e08dc229827b008a093c1b784ef09ca0d941b584eb040e4d8416c82f9260e05440fe8029022202f4a438c591a6e30ec2b683fb8226150c9b742f980e20f3c13d836b046e114c022824f06de13bc1ae84eb040e029409b813903d202f40148151271647442b48521246e13340bc831f152e16643b281131a6d08de17c83f51d9e08d417c83fb079e114c142827b051219dc33a82070cda158c29d85690b12093c11b8417187508de6518ccf1ada344416485430ede08da767c36f05f2380c2c480450aca0f9425d828507f60a241ae8ed512121e3c15f8ece9dab4f4c767d1f304610be613d8285046a114c12782f91daa380c27284eb1d9e3b8631d84b2896312c461f4ecf808a3b54a2a921508fa3b3a76acc3b1d47100461f42f9808a0be428e8ea3038a48540cd8ecf1daa3b5e76b84070826342276bcd2d0802343276ac4e506ca04dc8bc4ecf808a0dbc1ae836b0aca0f9495a832529da08c2751cdc11d3e30fc739c40b080e328c6b88da300d223dc97042f985f23a7c7398e029d3f3a7c200840b1a213a7e69884171a1139ce022836f06ba13ac29084b11a62105c20e8d091a5a1474a2a89090f1e121c15f8625046112c62058c4685f301141b78365242a39cc6778cc719360be42c382d91a7a0b246638cef06ba0d941b586490c860ef46a48d410a3a0eb45f0832509610be608b8e031a1219242098d491a5a0eb409b82f9175d39ce33a86730802101c31e85870a42011490a811706de0d741b5851d0c92190c1928231054e383c7398cc31996242474bc78f057d39ce6e085990ed21c6c17d8e73075a3172739cc9319fe3a743f94e0f8a7e150454b8d5d14ff24246c644b1861a29fa229c289189508d614484530962) (q (ReplayFast.packedGroup 6 0xb5c5c98bb3080a101c5db8c4b039e1934267857f0a3d29d63e481c10016089c5b08e0323c62f7405783d506ca01ac272806d088e112c6ac857f189626dc53a47c98382114c005822716c2380c8f18bdd015e01ac6968baf0f9234d45b5c57f16d52f761b7835d29d92dae2248d3c846f11145e1422788a607041b7835d044e02bc09c8c3f046e100461d8b6112120afa2cac1c11e462d8211bc453001601ac037806d044e07040578139187e0d941b782d7003a19dc33a835d09ca13ac1038237183630145ae8559057e14ec48485810afe302c25e83ff0b2a199460b4237987e19dc33a8207046e329c5cf85590a7615fc2258cae846f30fc1b2836f05ae19dc33a84e509d6081c5b58bbb1746156429d85810afe12f45e2823717852dae61f86770cea081c62585590a7615fc2258c52844f0d94005806b09ca01b4100806f08a60dbc04c8227175e326c16b8cc7058e243c07a89ca8f93002c036845300de326c0358baf013207042728365136e33bc0e787c8936f080413088f901ea26da113c00b03460c1403782270816100453a832d16d62e3e1ae836b1946325c0e5897496d709842334a7586ba0dac3e481cf039633ac4bad2b506491f2622984eb1d3e0feca2a83c32b5d089e005836500d61394036806f08a607041b784eb05ae089c62585810afe12f41a1859519b6112c5d145958a3e30842258b928a3f16545cf8ba70a3e2f122cac595196e32bc24a82cb150d16562258cff1b2a147e12c8495145d0cf665387c919f1089e1b2836f001601ac03782d7013200740e086770cea081c29d8559044e334c19e88e88017011422981c106de0d74056800b079a149c116822f0b2a575c15f851f1d3e17d46b38d3507fe345228fc0ad06ba0dac28f865918963a8c1e68c3a8b2b0d741b58aa31dae147c32c82a59a6a007e68a83fd1aa1002e0e08045015602b41b784ef06ba0dac0058351003e29d45c79232803f13bc1b781c1008a02ac0058351003e02b4229835d06d6081c5519315039e1654a8d82a5045116560e08045015a114c277836f0156002c1a88aa3039e4c5476b81170cee19d41ae836b040e02f407f85d52a82353c4ba82a70a76165461d83fd187d16566a88ccb19e6327c74c857f04b21fcc6ac4351abae04dc05e400b8382011405681a30156114c33b836f09de19d41ae84e506ca0dac27582070052051c2ca8a752bae04dc2ea830529d205440e18d4f12ea1c4c15f853b28ca242474f800b1a62359c6678b0b1a222edc67b8ca30afe26e401c80b304b208141a8400b96d6326c5b78baf1a122f8410280610792002a5b5c3ff16d62eac64b8cc317ba33ac01a80b3040a0b1c12c835094eb070402280ad08a613ac551923314ea5152659c41d080a34d2551caa3196634c41fe8d4c996710441ff8d2c9547342468684051a2117560e0836f06ba08a4117855f057d1656956931502a1114e2298c3b0b2a17540e094eb06de0d745514b8fa56a147a551cb6129da478a2cac453094a165468a8747894a081c2b28235194e07045b08cd304b63b522cac4530842108c2ca874704ea098c55192bb192d2a8e1038565046a323a3a3c3cf038219dc277837109ca081c3a38b610aca48cc7019455054e08d491183050ad216245518b8f1ada365423d8d910c1218643bf811325520fd46104b8f9c0615a42cc805b03822d8415387670eca1dc4089930307d641445818d6925520fd460e4aa3954632bc2d9937525b11d1e0e0874715171d2464b47478ae2016c2cc862ba8fe1d922cac45303820d741b285950c56344454b865d0caa33ac69483bd19860eb4513462b838248cca2a86252091175622984a503822ccc591923328aa17542a08625167d175610384531646159411a8b1709ca0f3c33b84ef06e2488c5a181c116c21294599836f06ba17545958b031d2d1756a2a8e030ad207049198305083a2cbc23d8b3f0c1218643c087670b32097458d4453879e19dc1b784ef0cea0dc427283650ce6081c1e487470a86106c2298235244614ec2b48589171e015403b807107e20b845828b1716862cec1668205150e2a2c11e85d50c564a725c7c7470836081c2298235082e104c5c786750cee0f3c29d85890382120659d8b1706de0d9416c8b1b04ba12025c7c2070cea19dc1e7853b0b1215a411a81c106de13bc1b584eb008a53ac056822d054e2e3c9569315039e0544014951b017a04dc9c58ccb193e304c5f28cf3091a09743b04b8f822e35346b68137176e333c651825d16a701843f9451fa62a073c19244538e8e105c20d85630abe14842a183c90656505402a807d00e22c5c5978b37167e2c142b88f2b167616cc166851f08a62d0a28fc2050c12147c387823c969f3b1c5a3486b879e07041b784ef06ba081c5c280ad017a0afc014815904511d1e2528c4a8e8b081418280ad03460f241b784ef026e04e45dd8b7b017a018401494e9028e002c5f544a5840e156474e448185922842229c6750ce6163422941c189024aec0e08c3e846b19dc33a83cf1cfd070611a81c1161d0c7e2528f788487111459d858b0cee19cc22385e505a62c120e0c1c1090209f462541c1849e103c2cf874509020c7c701858f0486090433b86750aca0f34924824f1866103c2b78765243a4edc246876d0d9e1d1c0e092ed18b11d1e2228c528383) (ReplayFast.packedGroup 6 0xfac27284eb0c52123c2598a3e867b0c7c25f84eb0906075c00581c11479075e18f84bf067a002c0e0867508a60f5c68a8b3300ba1e542b1946920762fac31383db03660c6c0eb86b719f2360c12f9367194d1e5619e83d71a2a114c599831f001607046bf8b790e661ce490e91d525da56746c18c1b26ce329c12d8cd287af114c1eb88f71645190e18d903b0c4d0f5e2b783d688a70cf40e0845328d20f0c62586430f2a2f641398bd68c870cf422983c30c86312a3cac00b067a312c2b782c2800f06d424780070d6d114e19e8c4b152e15bc18f800b0f2a114c5198b47968e324c1398c8e968f098412e8cbe946728cc600825d180928ce02281c128151d0e64b825d1985114e18f8a97097e13ac241874308a6124427283eb097e13ac259800b15d5114e27283eb063e12fc2758483152e1d0c2598045001607041b78365146629042298c24948301bc9f981370e2631da519c31f097e2a5c3a1833d0cd91d0e2b7831f001607049ad93670e864cdc603827318091d0e2b7800b2589190e7398cea8c7f06bc3a1431f863e311a23fd28f14710c7e3cd8b4708fe002c0e0831f0a0e29043248bc71a090efe3538a32863f0c7c3cd8b47001607041ae83650ce60efc61b8bc718ba4a3c519431f968e18fc30a833d0cd21374268836506ba2d1c1df863f0f36150419e800b0382190c62e8c37001607045fc831f171e409473a8b1a97f313941b281fd17f230cc13993a48c8715bc339807f25de16745218a330ece1a543a792e51a5118fe23f833d0c7e359c6bf86431b0518fe5a3847f0c7e315423f8c269977017401781b10125309e3218c588c7f002c0e0835d06ca33dc6b88d6f0c7e35cc66783bd04e639d25e3c27318652d1e23f8c590ca211fc19e8d671ae215bc3228d6f1a22359c0058bc7184e2f9c597800b038213aca348483168e28f2613cd110016070427580450786120c6b78bc717ce4c4c18c81c928b52f1e2a18bc692670044006819c91ef09d4661447f88fe23dc61d89330af20f5a5e3c73b16ed0f5e00585430b2e1d9c3a783d692670cf45e381c703822e3c32e85790796002c2758d7f166615343048c270e6648749db848d126612243f085210abe51ac6bb8ca7040a1abc2d98d7b0be225be33c8d84926728f44b784df010a11844994c278a9a002c9724bc79896002c2bc85430b2e1d9490e875b17f12ede962875a91ef0cf46b3847f11ee2cbc00581c114522d1e13a8cce88ff11fc623484b8eee2dea23fc47f0f370cf4625447f9a9e150c23f8579067a002c2cb8765243a1d6c5db92ee88ff15e400581c126e61d9c3b2874f243a1d6c23f8c07171e420458f447f801607043398a43001615e49b98765243a1d6c2a1879b0eda1b3c5a3867f18ba15e400593730eda1b3c3b2921d0eb6150c3cd8b47176e0f2c2fb850708fe212a5dbc1c1171e2fe2425c00b26e61d9c2a181c1166e212c32a8b3e88ff15e423f9372968f39fc5a385f118a52d1e00581c11b2e309c65d8b8f20b2339c5a38bc7176e00cc5a24e7f801607041ae83650d261a541df8a329a9f0cf400581c106ba0d9468a8ceb1a9e34a473983bd198639d61d68a329ce709cc6614d4f867a345468885790796002c0e085f70be2141c68c8cc31a3a14fc8fd82730ece212c32a8d20909716cc304884b25d11e6e034879a91ef011468885430af2002c27583c3090635bc2cb87670eca1d3c90e88f70eb62f9c60b83191ce92ede0e0805d00ce018c5db8b05171e2e4a692c13721112e3e02292ac8fc3013ca2243bb86ba0d941dd47c39b2251a45f8433d867a2e3c0e08559001619dc33a820717ba17e42d185590016070433b867506ba0d9433982070a7634943e188b7271e02143f08343077a225c17a869519cd2f7642087c8971f17bc6298b8f06ca002c0e0833d026a34942c2836f0bde0b646198c2f05922f72692c559038219dc1b7867506ba081c29d85f5002a0afc1164bddab02285412d8c2e971f17bc5a7cc5308962e5a19ec5f5169e0cf459b4b4f8ab2070433b8675008a2d7428f80ab0b46285a28fc36f06ba147a19ecb230a920cf45c78b430c8e2d3a5c7c3eb001613942758629169e197c2418b2f0966114e2478aea867b2c8c00581c128d219645848b2f0cb6190458f8b43091e4682005c33d171e070491994550016114c4ba9311187e2c3c2068c46971f002c2298b6b987e2c3c2018c3a94eb070427789b7887a232421d497586ba0dac27586252bc2121a19ec33d18950fe61fc8b2708022c8a19ec4530016089e61f840f161d007e9168b2b081e34b2005c45303820dbc1ae80450016089c9bd8229246608bc2af801f1a6a3b5c74f833d015e147e09c82be867b01bc0368c9b00d62ebc27283650132073c4db8cee803f07041139233008a4dec005806b00de114c00f85d5027202bc61d836506de0b5c20083ff19a62eec6538d67058e073c19e401f9dae007a113c00b00d6114c113801d0cee19d4103851f1dae25d46968baf1a6a15645b5853a92eb002c22982270a3e3b5c00e86770cea081c00f85590f93168c29d451f844e07041ae836b16c2478ca2a8bdd015e05b43e4851f1996101466781cf12e9147e005806f044e0f540e08b611c06478c5ee80af0f922e3ca2a806b00da29d428f4b8f993e101465181cf171d147e057836506de))) (q (ReplayFast.packedGroup 6 0xb8469e41d78096310c01c800707ae34d41ec81d71a8219e43308d4887b3001c6778559001607041038453000e09c466343d78096158c2528cd307b235ec00581c106de0d941ed83d7194d158e2528cd304b60f6c65343d9809612946218039079e19dc33a82070b1214ec2b185f112de35fa025c04b07b21af2369c06d23611af60038c3f0c56190c59d462ba6c6314a1ecc04b188600e400383d91a7a18ac0eb8d410cf217c46a4462b800e34f400581c106ba0d9467782770be2331c1de8e751a910f660258c43007214fc00581c107b21d24657857104c6016c3158bee87b319dc33985890bca0b141ed83d904ea4be21ecc00b185e016c072404b809630ca0ebc1c10cea158ca3481d685c301142e9800b03820dbc27283651016363c0558c9b175e0b8403682cd1226080407a89ce8097310c01c85c10382012c1ec804500e253ac09b851f10d6555c11643d99886012c2b580390a7e002c0e083d9164609d42cd876502262a2c35dc2c90ef90f66621804b0ad600e429f800b03821ddc1ec86bb16021af459f873b00160704912800124621d2458b46bb801609d499787670e9e1c7a1ecc59325de0f622afc2c505924ea458b43d9801607043398a430382002c025836f06ca174c2eb92bb05b22852025c007187d00e6003800b03820f646848d390abe331c2fa8d3500722c9c022822f060a1aec1398cef07860c646a0804b17c11aee0e088c916de17d469a8cc70bd634f401c8b27295a0a9c005932f0ed21c6c6548d25175d00e62fa8d35198e002c13a8039265e17ac69e40398a8607044648b6f0072002c9bc43d98016070433b8675040e0f3c25283d91a2a35dc464855f16f608d429d8cd30072329c2b485891af60b243578b33008a01c4a758745045d1abe12d812500b650c4acd43d987b2190e95d8f2a8bab4eb491243d987b24aec619858184ba30ba1ecc3d9001607041b78365040e346468e8cc30abe08d464b83d785b20f5a1ecc00b0382081c1ec8dd3265e23242af8b83046a00e45d08cae87b30f3c00581c10cee13bc1b884e50ce6081c1ec8cdb19ae157c9118ce30bee339c33f8a4287b31d9408987670e9e002c0e0820707b23624464855f170608d401c8caf255230841fa8d6d0e9648943e143d987b20f6e0e0874887b30dbc1b282d90016070461783d7859228520ebc65d0c85012e2a18b770d761d3c28c93ba800f075c1eb87430096001c6a883d91aba0f6c00581c11192157c665827504e609745958cf3193e01149ad87e10baa35843ca8be487b7075c00385ff0096075c1eb8743000e35442a1856f00160704665827504e609745958cf3193e4d6c2c58d6128d62edc60943d9999609d41398b2b078633ca003c04b03ae002c0e0855907b251a45f280070cb240ea1ecc1d700960f642f38d590382112c5d9924d0096075c1ec85e71ab2332c1eb800b06de0d942758c9f05b20b2412c8cf3288e122454a43d98ab2012c3a183d703ae29d41f5800b038219dc33a82071aaa0f646ac85750b660f6c29d85810b0a358464f8e990d5e2dcc9c78ccb04b62cac3cd844b17651abe102854907965704399921d0d5e4b543048d4d0cb235721edc1c1002a501402581d707b20f5c53a836f06ba0afc1ed8d630da6198467946d3999607042ac8015045e00741b7836504e209645958c9f0f360b7443a43db83ae26cc1ecc04b03ae35542ac800b038219dc1b7867506ba0d94103857f0a760054a0285ed19960afc6b183d919e60ef467843d98096075c0e086bd0cf23572025c1d714ea002c33b8675040e23dc02585590afe22bc29d404b91ee07041ec83db11922dec223804b16950f6e1ec88f707ae07041ed8cd316f6111c5dd9059194e096c599813321110f6e47b83d907ae012c223856f001607045df8a331746162c13a8273160a2e9c9ad946b178a2e4c9e1875a80970f5c0e0905907b6012c39b8c8f04ea1b4c58b473780960f5c0e0826304ba2c6c369c06b026602aa1edcb6304ba2d7a1ecc743088e00e447b800b03822a5c669812907b22eec82c8ca687b31d0c1eb800b04b609645998cf907860f6c1ec873708b31b4c22c4a3397762e8c12e8b9e91ef1d0c0eb8a750016070433b8207088a23dc6c488c90abe17445c18a331af62a5e2b793bc946719d445785a32a4923de222874307ae002c2a488f71676017401983d90e7a1d3c36887671466336c095827104b6023c67f8caf288e47f45f881a5184128ce6bd856f277d23de2e0844503ae29d42ff804503820dbc1ae8b5d26f6111c5e182bf0f3701ac02281c10266497c8c194748f2b0c146a3474383ae34343a18d150f3634642f387948f37075c68687950f3617043a18d150ab2070433b836f0cea0d74103857f0a76005411682bf03821d0c68a8559040e19d433b857f0a760054117822d20b2325c50b83d703ae29d41b78cc304b62c8c09994752306352a3cdc1d70f3634323a1c1d71a1a0f5c0e08445088e34745d590590e851e6e2238baa8f2b111468e40078cea189c32c86410cb60c146a68d61000e33ca229c6770cea2f721edc5430a9a35fa1ebc00b038228a219ec4451b110c7e2228b8283af002c0e08673063e075c3cd856f067a51a461d920f233e1d94089921d266e2f241eb8bf526ce2f540348239249e0b14246849f17e2175c52143d7897e) (q (ReplayFast.packedGroup 6 0x1d9c3b887810b86146c30c459580de4c4a2b1c1190119024602b812108420242252c0590949147e02e80312471129601881ab04d6024a234c28d1075114e5bb830d23510f6672e8df704d2386219ec38529ad0c7e27c850c86373ee46f1811f1d790bee2a495c085c30c6c8028ff7080e3fa2033c1330386073c033813925764d6c25c82e115d603260648f3709263fca064c491091e3d02033c1330272136c95d82e10272068c18f84db01924d6c0e192bb00de04cc19e84b9041201040338feb1e6e3ed47f98493147e09a49738eaf0a420bea033c3710d6e019c0318ea686e3111c761433d9e723f9c7fb959f2001032626d80c903aa4d9c95d831f034601bc1048133008204e419e8a3b019600a4234848525ce4bd42c585fe867b0cf41ec8feb1d7e0dc480943d987b23f2475a83711fa50f661398eb31f6a3f0c1b8c0630d6d0cf68028fb904e63f3218fc1330272136c18f41c18a96070217dc22d045e0584a8d40c9834601bc1048133008204e40e581c9236e05b4064822905f63abc7c9848d067a4aec95b433d9f2a3e347c78f9704e6131c8eb859e85f707240b382fb12fa04e40e58133063f4aec170831b86363fe42058fe6863710742028fea85f70bec7dd826d1f610bee13482651f9d0b867f48ebd088e3fda165c82101f221da11bc57d081204ac5dc41c18556099490b400b8b1e19b2003c0070016310a003c595000d002e0058007038248cc5b091e328aa0b2c1b7835d05c205b411b42e186ba0dac31283248597001ca2a91e3001607042b28b6106de0d7427583c30fc2121c0e78237a9da02ba005c237000e15940e082e105961f8417d831b0e8e001c70185690016070469c8d3517c223242bf8585005e2dbc6638d3d07b2326a18dc2fb0382001c2b282cb0fc248cc18d82e1046e380c2b48b61054e0f3400586770cea0c7c69c8d4117c223242a0802f16de147c663827507b6166464d876924921c6c69e82f719520b14aa08bae863f081c0038565046a30bc0038e03038248cc17d82070aca08d42c983710a3e0b2c18d82370ad2002c02d873701221b3c3b6908685f7070400382e1046e2d841538e030aca002c1038b37164e232425282350b122c0458d8b33162e2cec094825d0abe48d2165c2e1000e380c2b281c1040e0b2c59384a5046a16242408b3285970b840038e030596164461f42cb8a3e0b840e0800716c20a9c70182cb0e8e34d46638cef193615fc138805b0fe634f2165c51f05c208dc00581c10b264bbc18f88c9059633bcaa78c9a8597164c28f80071c0615a40e08b61054e014c00582070b121c7c22982cb197e33fc1ec8c9285970f34aa78c8f195e167c91a87690eda0b2c38d86cf173e0bec5d495c5034606c4a4d81b718022f5465184a30b590c7e0e0800716c20a9c7018d3919ae32ac2c4805b0fe63622170c0071c0615941e686770cea0b842c292490382001c5b0845527a6478a170c0071c060b8411b81c116c20cf42bf831f1aed0cf611b800703822d842228d89063f173c8f142e185c2158c2c98007046e0704919800b00ba0dc49d7851f012200b418f88c90679147e11b81c10256049c66b88c916c50b862c98237000e0704919800b05c201741b8851f1956323c464812b08a6517a28fc1c1000e48cc2c9837100ba08dc39b8c33001604ac28f959a8e6f164c003856500160704017845311922fb495387e119f5147e00593ae88a7001c2b2800b038200b470787e10e3d0b860038e030b0e0704919830500162c6c58b8b4304ba01a49538b1f06362cfc3048bb10a82496211bc455000e380c2e084530e6e08dc28f8b27000e002c70184530e6e08dc599853f163615a41708b1704ba2fcc2cd42e188a608dc0038565079a19dc33a92490ac508de39b81c1000e2d842e0836f06ba0afc701800b0e8608dc2c5873b05c22ebc69a8cc7193614fc41942e1846e07040038b610b820dbc1ae82bf0e76380c2c3858b0e6e15a40058447173e2f145dd8a3300d214fc2cd875d0eca2e4c089921d25824b5466242378382001c5b085c106de0d7415f82e1046e1cee0e080072466014c1e6836b09d6081c39d42e18382001c5b085c106de0d7415f874305c234f23a1c1c1000e2d84a7580dd23c50b862e081c1000e2d841b7835d05c20afa39dc06b026602d492b80a723d6364c693815085c307040038b6123c60374a7582e08e6f07040038b610b820dbc1ae82bf08a6380c91984a50afe1cdc9cf945501ba02bc0b68974846f111c11b4737964e158e2228b3a88a7170422985628e3f2dec5af954f16cd158e22a80071c06158c0038e030b4607040038b6106de0d7415f84551c0648cc00585ff23c6162c2c38c5f01ba1c7c1b8897c8e3f139427584b31ace334c69a8d830256123c49a46bd8fc2121a1b8c07f06de0dc41b292ef04ea31ca315cd35088a35ea229c5c108aa001c70184530ac7129428fc5890bfd114e229851e8a8f111466d451f98a6111461f4453800e380c2c5857f28aa13bc2e0845523c655e40058c4b185e2f34619853f005e0f6e131857102563e121ecc2c90d5d0f5e95d8caa83af198c6984007800e115453a800b1585012e0e780ac8073151c3a78767277d001e003800b0382310c01c85c10096075c1eb8d351a2a2ccc2a48c33170a212c31543d7894a2c9c5ae85ef0a3e) (ReplayFast.packedGroup 6 0x84417790349093086c4d54845853203e4681483d81b610f219fc381067e4632415c0db03d520561d2956e9017100c6f247bfa07a40c412d8dfa8f2b0e94646405f80be22123c0cc5d18b64622398d2af2b191c76144822e89cf139c286468f8c9e1a322d6c1dd0e6d167e0018884888716b485d442589ea12d2001c0030e621a9ca7883d3803a005493280ac8007000c454859f00061a3c001859f0e3a110c20583ff084a1cc41e7801d002a0f341e98023096a118405580a90f7e063c409810d01ea16bc76f471d89ea1a3e1f688a48b3f109438e85f50b3e1c74212868f0f01167e398871d0b3e1e545ae880b00060f3c43088150b5e20f41328f90902b42fc81b82af1d1d1e062fc80b08b3f1cc438e84250b3e1e0415e459f884a1c7434785270e62000c1e7801d002a0a2411780ab2bae17bca09813727ee167c4368fb5140e3ae2405c4250e3a1a3c1e78fc88f2b109438e87310f0300742d795d68e3b0f341e7871d1fad1d161cd922a8e3b110c20b8814884b110c38e83cf1056110c2028744800710943498443101610143ca884500061e02422c4431016102c3ca8425079a17e47ee483b869202a2415c3cd1fad202e1e68795079e3f5a3cac4250d26110c1ff841708220f3c0018fea8d1f1cc4145882a884b110c212880b0f2a20ac3474831875a3ed2410cfc7075a3eca3cac8210f2920ae398801d2626005405583cd0cb6118424588ca9043105c1ff8815879e3faa405c4430e620f3c347828b0f2a0ffc20b8fea8f2b0f3c1e68fdd08163f5a347c79508860f3c7fa83cd0d1d1f0e3478ff48f2b110c1e787951f920f341ff8fc68f37152c4794795875a0f343ca83ff1f651e561e78fb4884b110c212871d879e0ffc2088fe6884b0f3c1e6842508861cc43c087950e3a007439883cd2626196c245851111951e563c083cf079a0a2c38ec71d075a42ac20290ac8f030f3c1e687812202107487e478188161014886471d879e0f34acc840521c1110e22185af0f35168615585a088cf0e84ab744438f2a149c00a8443045e007439880ad0f360d0c3c0822d0156119c38e95d7026e17bc2cf87c304b23f323e1d08d08963b3238ec467002a007439880ad0346110c3c08527045e14bc1a187c307fa43cc97382592105119e00a801d0e6202b40d184430f02149c117852f06861f0c1fe846710161e6c3c085ef0e39119e00a801d0e6202ac08b80ad0346110c3c0879b0a4e08bc1a187c307fa08b415380690fe6119c87985ef21f1119e00a801d0e62149c221822f015a068c18284668f87149c00a822f0a5e0c1400e83cd21ca4b9c83c825908cd1e6e1e68fdb0f2a10048024795879e3fa23c0c3cf079a1e043cd90ba8f03005400e873101560f3c1e690bb0f0204dc2f78ed308964342221c3cf1fd20f3422187950f37433420090ae8f2b110c1e687950f02005400e87310156575c2fa845f0f851e56221801d0e621e54aeb85f51d211e561e68781a18e0ff48574443802a007439880ab08861e042fa881529ee213a3c0c3cd200a10047ed4443803a1cc41e684430f2a575c15e878110561e6c8024781879e0f343c08401109a0ab488d4781a0a60aac8ac44438f0217bc40a844307fa3fda221c015003a1cc405583cd208e446c155882b0886211240ac01d0a5e0f3c1e6881507fa41141288830902b14bc00e8f9304a2202e97390828f031cc400e83cd0f021e6c40588212bae0af440a48218c02198441083fd1f2609948794821a08e09948724815802a007439880ab026e117c40a882090634b9c83c4821a0ae112c764481590ce0aac1548ea09017005400e8731015617fc82991592bae117c15587c3857a219a3cdc40104d2411a3cac795221610048a54795880e0ff488c47818e3a1804352884e8e3b005400e8731015614bc09b83ed10921c7442992e705b620c44dc85d71ded1dde87f840d08461064880477189f613ca3a0c3ff081638da38ec4fb0e391cc61e687310e8210343aec3ff1bb91d0e20b8e448e831cc43a083cf079a10647eb4741879e377a398c3cf079a1bee7ed8fe90806378a282c3a122f1140e222901a878f140c3529003079e3fd42828009078e0f441e9873709e613e445b8815088e111467e45058d4a3172281c00908b622ba1e3c1dd0ff500261e783cd0012140c1e38741187a0ff438f4503879e30fc20083fd0006312a1e3c05f00120f441e983c70a0a140c2794505879e1dc400182e0878f0f441e9850509e5017e00483cf1fea1d741ff871f2015002637d83cf079a30ec7f28fd7187210143a18fda80070f3c0018fe70bf23fd2001c777078e007400a840307fe1e04801900b1bda000c32c8665204640842a686090e6217bc2fa80ab015a4ab480e9019026e068c7a18ec500be125400447319faa093c14482831f3a3ebc01f92db0e6250ea3c0c77707fe197c2fc8ff68eef0f347f285f91fb11dc620883fd1fd11da61e783cd0ed23f5c2038fdc8ed30ff42098fea8ebb0f3c1e68fe507fa3fd23a3c41b26791c7e38f8c4118861d0c801471d879e0f4c38e46fb8e8a1bec1e68505187630e48c44745879a3f623a1c50323111cee1c083c08e6f19cc27b91888e3f141c62d85070a0231748c446fb879a3f9235bc54b0df516b686984951eb1167ea0485f505790b0e2b684170585146e2a082ad0b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31f42a2803107b60f5a452c52f0842001c29f82ab2576318441985ff29162e6a297c52f1aa91e8e00387a3114a3e4c59582690a8a00c43a691df0ece16642b688ae914b2194452948b0bfd22ce95d8290914b1e8c00385d510ca2294589826925762c14003836f06ca0a4416b8c7b162d2296210812b120e17fca4581428f47219400386770ce631e46a88d771666152c09582670062485c37e87730e360bdc16293030f4635ea43cc007114a21e463e48a585560aa45bf48658baa001c33b86750aba4bd42e885e92a0e0a4445288651f262cac5b98d59193e0494164859e90cb0dbc1b282d91166097443248b3800e2c5c6308caf2a462d7a432c0070ae222cc4328b1319022d6c21082c9005a1aba432c5450552219458048b39412280421082c9167522960038c791aa22ccc5bd8d7b194e2c8409582a917791756003836f06ba0ae497a83d280732214625803918ba001c4528f931a1a17a46ac856b0baa25ba457c64b1ac1229601c8c5d187617a462988a51153001c61548a58ad6104c4b7489d8cc62c2a44bc663165d2196210803107b5185e054947b24d100e64428c5d007234542ea800718da346415584ef08760dbc1ae82bb14d917563318616807313bc21d888518ba001c2ea8549113a159c44b886500723e4c297803f2b2100e643280070826224c01c8c849147198c63a48658006001c1b7835d057619dc33a8c791aa20aac536886507fa17fc797853a912f000c277843b000e0dbc1ae82bb0cee19d42b4853b112e31e41558864912f15b444b88aa913b195c62e48978826185c3288d609127152401f82ab2b2517560038d5518fa35dc13484130cae000c6bb80070cee19d42b38d8d0baa15a42b8853b041232aa2eac00718fa00fc2ea86631ad122163308c5c90f30ab45ad48759422281416488408a8f151c6654841800e32041558d88904f28241f68a0c90271d3c9ed48078ac208d23ffc13925611fee08d859e8f4b290c50a802313751e7e19888f28ed3119426584828e3f31bc3cf8c9c8b3f09a41548c908a0b000c069935687a33ccc6ed81a51e090f3e0638174879b00449504027aa26009c6f2825b1f4d009e13a825d1bad000e0018892804753948ba91ee803b0bcc35f40039466224c1e6859f00060074011850109f2043401343cd80061e945a583d11165017e3ce94e4802b0dd419883b2801313f428240039126221400184d700be228c442800300121c7c28087690cca0f3c00e8015079a16bc0568821115e10541fe8dde8e3f002434995268a4f13dc34440278e3e009c29347f984d621e23f7c4e50a1d1f7607887dc8fcf0e6c8cb47dd940e3efa3eac0d90571017e02f88928f5b02141788b068f4b007400a80a88f0340b43c0826504d2094483a478194ea094c83547378d4e4d32293c5271ffa112c75d471f804e149c22284471d8116b65a78c3e8a6b1a9c9e4452f800e3e4c1558cca80bf1aa402f43d386de24d21e3c407084238c202fc59f078e140402f84dd07a60f443fd4527804e0f3c7f38eb908923fba1e3c027078e167a1e8c3cf079a2dac43a918880bf077402f91890b3e140401383c78c06199405843819f26381c839423189ae05ea02fc38506ca0f02013c5350a5e224c02f85ad004e1aac4ba402791260e0411880270d26143a013c231004e0f1c2f4957311390f1e118802700be07741c09189079e0f346948d491ac60ff444b4231804e017c0ee8381231228ec1188896804f017c0ee83812312009c1e386950f02224c02f835d03d216b454b800706de005401185f10bd20aecab980e8878f017c44985ad03ba0e048c48a3b078e1a4c2878231116d009e449805f03ba0e048c48a3b0b5a167c1e78027003a0f341e88527104e134445b819911a208c40c18c1318160ff460746f78d4a143a293c695078f0f1c44943d186f228ec449805f0b5a167c2e987ef0faa1a541c9953f0f4a1e9c37b86c507a21eb438f812f02460ed21e8ca3b00be224c23083d10fcd0e06293889309ea28ec013801d09f206642cf8501079e0f341c0873710261f7446581831eda3dcc209889d11523dda39bc8930b3e0e04280805f0b5a1cdc46288a90ed11cde44983810d2a00221c0c89300be16b444b8381116d149e44984f500be16b446888a507031a541e3423191260f3c00e8015079a17bc23080a91225017e11887ff1126116cab985c101821cdc2f487f9100e1a5402f42318ffe224c22d95730b9e005429385e90a5e14d42e080c10e6e1794a6b8381046202c42f3801d068a4b9c4204b4b89ae167a590c26704a209a470548418ed2210254bc8930a6a14bca6885e49083486c4204a959f7a0eb47e84a8ba04e40d412d8df294eb418c12b90a09477224c519c4dd0b3d273e353833c93730294a1049b399162bfa4d5d03f20be09748194975867a17924b7c543007e09a49ef483d81e233f2282c1050a090f461e883cd107924d600382ba90eb0f3c1e6887492270fe464c48f7800e0dbc1ae82ba91e72bfc3cf95a68ed31da41e783cd1fb23f9c2008ff89197232c452484d87162132465c3ed112d23262078e32915f0f3c1e68fe71fb2100c6f048a987a20f342f785e7087521d65908b0c90db0e9416f486ba0c24374128909690cf0e1498448618c9e1812429c39528b9213e31284db1749213606c918e9097) (ReplayFast.packedGroup 6 0x151c03681bd02964a14054817b219e4e7c24146bb800e32fc632830b19bd151e00184eb09ca12dc9c4836503fa001c33b836f0cea17b42fc85a90b5e168c6728b250a76285c01081151d5e1aec2a38cc68d770d4441b462b800e18ac6348c85061a2f42318ca5910b63a74551462ba4520c2c1878bd88c2f001c43c8c6516c60abc66b458180de0a0c98a43bf8b0a0a0c592435184ca094464942d3800e32241848bf48487069c4ae41d797221cd46cc4005800a2214625400586a230cc121858118ba195c3258663054a001421181d71ae2328c321856d1ada1dbc35d400598ba0d446198007110a090c03f82910b0200142f8836f06ca0b6450a82d3077d0f4e02d95a085a70d741728a090bee0f4a121c351186600144428c5d05a6090a2afd2ff01510b4e3218581000e195c32582a505a618ac2af8b8b196e185c644455f8c860a941b7836505b21604003856d0b321d9c2af91df0c6231822afc56d06de0d7400382b900e20a9432187670eca477c08992a90bee21e42af86c31a2e485c5c1800125791b0e10280071902321416485b30c12215c974462b80e22e141a487fe8abf001c60e8c7d0386345c3ff8b7e85a70a941b7836505b216040038b1705222d0c59d8b3f040a15c42af86090b3220bc3b392e90bee16cc59b424398660d440028c5d048618ac32b8663054a1b0c74f8dc10b02001c02382d318e2326c2cc87670eca477c0898d1716e22dbc5d78139086a499a169ce9f008e37042c0800709de1394275840b18ea328c2cc87670eca477c0898d17299e331458582c500d60b4a1ebc00718ea0aac1eb462b8baa18aa1ebcda31d3d090e6198351000a221462e8dc10b02001c272836509d6195c3258663054a12cc12187670eca477c089921d07ae2d0c65b8c891ae235145b894cf1a2e4cdc5e282c51716309409b8d4301ad0f5e27584e5096616041eb84eb09ca12cc00382430ece1d948ef81130e3231c464d8d1716e24aa45b78baf181e04e4020806b038602a238cd21d02261d6c38c8ca3198a305c09b81c325351c66003848f25aa28fc9278055069231843ff86319a2e2d7a1ebc00705220f5c5938b2f091e28fa1a8cc33000a221462e80070c960d441eb92bb0e322c4c5a18b270a8a15b436186570cc64a0459f8b2f0eca182424792df0c611c6662e92bb03ae30cc62e8885000a0d441eb864b0cc6001c6158c59187e311c2a292ed257e56da361c6c3164d075e211840f03ad1b0e205889687af001c134827516250d46325800704fe16541a883d7015e073c6158c59188e2f3461d82690ada467a1ebc27f00de575c1a8836f06ca04dc1eb93a924820394315c6631d3d0f5e2f882dc86a3000c13f859500de08241b784ef06ca0dac275804727ce29041a893ca854b001c2a285411909090ea42859d0ada32da033c6c30842108c6a64005800a30ca01cced7054900164428c5d09d600e4121804700ce4bd4a8a85e907ae001413f806f0b2a02b40e78657090d001627784e509d600145bd8b73083a2272002c0070f0a00147c98c79083a228a002c62b006e0aa44138d51194e04a416487f305ee00144c58718904f30bc68b86f9022615ac6fe4785800e35ec6408caf04d2151430bcd170a5f15c49f443d7910a00e403392f518ba17a4072c8a918a6312c3c28b5680cf000c01c8243008e2214277852f104e185c072827f1446165405681cf00ce10fc1eb4617808e13941b2947b015245e42ea813310f2297a072c52f110a00e445485d506de0d9433980e5058a0b6416b85d301e2522c30b82ab1aee34e465585451201185e5378cfd138903964428039048622a4413852f008e175441980e50c2e503c42082c7088e293c1558d389083111c64d40e5a81e0392419c4ef05a610fc43c8a6c81cb18ac3398bbb173e2efc5d78545055601a40728a6f00462712413c52f110a090c454836f09ca0d94339806f00da01ac10082d70c561e9404d8b970c2e048c438462b84d2094465346179aa2327c2a288328a5f31744428039048622a42ea836f09ca0d94315806f00e201b4035884104020b5c30b8827058e219429782ab088e34e2432c90301ea26fa413c8651775185e454807100de2104128836f06ca01ac16b84e500da1754275809b0cc6185c25a8a01104e0b1c5d7462b98ba2214331862a90cb2ecc2038bae9083329c64d8407193d18aea0782e08c2f14bc1558cb31ad10f5e275939285a713941b281330c2d090e01c85d5110a317400383d70f4618ac1218f9318f22c4c638842104ea28242ff8291088e0b4c5cd4243800e210400f826914120a449dc876723be1d340188b2b04862c9a431c56f27b921066a88d77166634d4095854b04ce147e204851e8c571e8c2ea86770aba4bd42e885e9108218ac6a848418006210400386750ce6007c134886314de2824abf82910ad209049ee8a4f0ece175c8ef8d171705210600388648f47001c3d192f50bd22104432cf9318e21114640484185522dec5b98b0116de04ac5cc47a3800e14bc452812b0f4631f46bb8b991a711e8e4528007055631e463882750a7e2f4c2b7805d0eca1114420844717360b4ca3f8c6085a719dc339858b05a617921ebc039110a317400388650f4622941eb8c79055635da452c00716260aac59b43d798ba221401c88650f4614bc0038421114a)) (q (ReplayFast.packedGroup 6 0x4c549ae82dd00724b040238151258e02aa01cc35d00de002c98a80050c56001c1b5832318ba03b495d859309d6122417c85f700722a8217cc35d01da164c003836f057617fcaeb861714b50b4e2c9800706de0d742f485f10576159c00f87a3141105e60018c5d000a03b4005823f0cea19dc10482410a761924149806706de0d9416e82d30b26001c14b836b06ba195419183cf03964c1c09981e902f2135c03182f8879f00141ae800706d6002c62e8655064618ac35282f9800603b495d86750cee082429d85930bfe157401c8ab085a7164c0038297049e1954152835d026e4c1c31583b70bee16642b38c110ece011c8ef927b0c2e08546154293a576525462e85f1187e310c2238b96846b011c1f140678ada15ac6ca400b801603b40028007178e31a41348cbe8017019c95d800a80c718c4615400b80060a4c17c823500ce08240768593000a001c33b84ef0cea1394275800b270615bc16983cf07ae163c29d87630a7a18ac94080510eca487499b93b707de2ff4589805500c64cec0a581bd173634ac8de43d7800613ac277800709ca4e0c16982090cee19d433984b3147e2bbc3368561249214ec640824111b50f3e0338293001613ac277800709ca4e0c169800501da0be411a859306ba0dac1e7862909662abcabd866c879f019c0058007000a0be411a82090cee0d741b58c890b1e1d8c1918aa085a7001c246848f1ef23222005c00505f208d4003835d06d6002c9c683211542000c0768545000a019c11a86750cee082417c800b0ac214ec2b4859d0ed647549c6858f05260b4c1e7848f09850f3e677830917c10b4e1698d048017000c076800500ce0be410485930cee19d41e7855d001614ea1e7c00501da151403382350b260f3c67d8d391b1a15bc940830b0ece1d948ef921d0cda086400083ef091a3de21e7c00706d60d74002832301da1514033829305f208d41eb85470c5615bc94080510ece1d943b691df243a1b3c10b9337186e000c104830b17be2e1c6118b3f00f2052c0de8029079e02a21ebc00706d60d740028323046a31743528ab085270be411a80ed000a001c27784e509d631d467b854504da0a4c69892810ece477c9088be7271a35bc329943b042a00dc58592f507f50be611a806701da00141eb8d112576001c63a8cf704da151417c8d3087f735a41558cce87af08d40768005052622a461d854507ae33bc2b78351049e09bc58f85970ade1d9c3b2874f243a1d2c99b8bd90a2a301a1ebcc3f04da0d462a282f9a502204c3b34293a576019a11ac06701da12c462e800501da019c14982350c2a001c2a0835118ea09b432992bb1a6215bc9f48d31080e164c17c800718ea08541eb8cce86a30a4c11a8615000e1504211840b083a4aec63886c3164e34b413689091a7217c469e856b25b21d9c8ef82150556331a149d2bb07f508d6104829319ee0fec6808417046a1584675429386a20a4c104843b0816107420b86430f0a1f242ad82351b663a7a2adc5610ab634623e4cd5d14fe3482321c417081608243e482350fe615843218d908fe7190c68e47c9800619dc33a8e9f1a8234f42b092488f0b10ec20580070ad64aec74f8d4118e24e341368be125b24794908443b9ade10ec258d2bb1d3d10ee001800718ea09b42a282090cee19d42b0938d0a762f9c2b493ea86a30824211840f083635bc69888071a210a4e1048b2f167e102c20b8b27100e2c8a033c0ed0b26001462e800706de0d741b58b4709620a4c3c2806708760d443f98b13165e2cfc20b8b230ac24e342fb878f06422c2459b8b0105821f223f9c00706de13bc1ae84e506d613ac211841b18ea35bc6888561271a17dc3c7832117ce35a41608b0b0f930c241578a02887733dc2118b1e86a3001c1b5835d0c2a0c8c2c9829306a22c4c185843a86a3001c1b5835d0c2a0c8c2118c750ca60d423c2c00501da2d1c2c9800709620a4c51444b181da001462e84b10e691d6e1908c2b186e2f341848a1c8963001c2c9828f168e0dbc1ae84b11a6e30cc5c285f7057221e45024735800a001c0768593051e2d1c51446c38ca6102c2a3465399ee0c2c6b74631986e0c2c62a45479a820c2c677435199ee0d44651443b800e2c4c58f8b1706a3094c50e40ed98963174076865f0cea3174002843b0ca6001c33b836f06ba13ac31883510aae154c24182bb0a8e333c35d8b1b19861064556454789d6120c00386c30e6a151c3ad8c7518da106451e454789d6120c2a38a3c8eb71d6c1558d691a32363420c94a28eb72824501830b1a4210646b747358d86001c58f8b13114a4c6459f46c3800e1b0c58f826516250d4633a86770c62001c1b7835d06ca17b439a82091abe17cc35382bb0eb61e141a886c316251e1641684688eb7082496688368e6b000c33a86770f911b0e003826704e231a2318c003051a4b5a2a3ccf719d6106458f443b800e0d741b5843a81db312c0028c5d000e0d741b580ed0877194c19140ed98ba001462585470cbe01b4329835d09d603b42ab8047273e0f9c24381bd0152433c94240ed80060d7433a86c3000e19dc1b784ef0be617e42d485af0b460aec21d86310a2a14ec30b83b7004203b22a3cc5d000a1cd432385468e6b197c62e46c38cbe1b0a38cc04300da052c0ce929702f51b0e18286530c56010c1ae84eb0c8e) (q (ReplayFast.packedGroup 6 0x386ca9f47cd8722203a3e5c4f5099614223dfc673074a46423ddd4db0f711ab61048207207e1ab485447b9803e223a3d7c013003602b23d5c209040e21aa3cfce8b1b3a095474342fd85fa1efa3abc209040e26aa37dce1104aa418a313c209040e3eac7e082511f3114de105820d07065434a84837285fb3eac12a8de8803f0bf40868013004a007c29b93972a3e05ea29bc2fd003e1aa4932810d002600940ba86270a6e1fa2313c6a90a52004c26b94d50a22138422e83e5090914de012801302ea14a429c8627108e22c4009801b011602b437d401f85fa1aa408685290026006c01285390152007c26b862702f622c437d87bb010e1f6200fc5290026144422d88cb07ca007c455413b8706004c1058207004204eca8642fd85fa14dc3de951f113d14de0868013004a1d5c29b817b0f3e552445c479f8a6e0bf43e545378f5e1d5c1bc82fd021a135ca98951f0f561f4429b83310d2a569c3cf87290f9a13d45a447af85fa1ee4a8f887e8eaf222417e951f0f5d14de0098025021a1d5c26b817b09a21f2c1db835d0a72009423881dd0a6e0084aa4881b09f2530a3abd4f70f621a9418f42fd8a52004c08682fd09ae00940bd85390c4e045c00d80a911621bec04387568df7081c945887e85fb045c009801b01521a9429b85310a5214e4288845b11960bf400f87df112a1bec41f82f523291bee10482070b5e0a4200fc01f0df5043e0fe83a1021d1d5e3ec810d8eae137448186930a22236c46881170026006c010831f08b6043405580e71cf91d5e468811700360084481869309ba0c7c086851111e6236c1048013040e116c05587570bea39f4074838b2a19240e35289028eaf1d5c53d8fa704aa3e5a481c8f30412081c7ce8faf04a23f12480c0f51d8923ce41b88db869222a23c2c78524412346a8e87ba90db1a6c43648cb8a62006c8e848c581923fa480484951e7522de7a68f47209522be1978882915316bc9fa48a589f64f62406c0f701ea203243ac8751109228e08c8dec913b178416c48978412082c9fa85e705b106be0d78de2851b004c00d80a905192216104820710f33e3c7d082511f6121d6104820729263e7a438c8711b963d9c0d88f0090e321c46dc81ab1e3521c60d381a51c5521963a08e3090b70b746af84e490af005c00680e683e352240f84841909e478c8fc483384f62c923f9c017001a1fca417c39105da34ec6ab482d87424d4a228c45707da1142413c14b076d1e5627f87948bc718dc2f1958490270e8400148078d361374a9e47f389f2151c08081fa8f9311b40c984b68f4b060c7ac47a3a4fe004490a439f89ee1a8c1cf868c8f0b017c394471f8d2a1c7a344c4fb0d11000e27c9353000607f23b1d1c723dd090e18482428ebb096c95e40d781ae07dc8fb8427021d0ab62ae9365247a10ba061c2ad01851d6e05a804900051cd68bc835503d117462da85d08e3b015c5a246c380ee474a35dcb71248a529a2b1c057005a158a329d0011d8604846f546438d4a472a318c673074a462a315c4f52645185e22e850e8bef534c26b93348bab04d493345ad88125272001c00322f50bf600182fc8b4f000c69f4597800629322b6c0031a15156e00192128a8f000c6c9453b800650d2278c0031ab513960018d2a8987000c68344b1800633721b6c00306d9122600189308903000c4bc443b800624621fdc00316610fe6001952487af000c60643cf800630521ddc0032aed0be6001957e85a7000c8dc42a58006546a149c0031639092600185a6848b000c92a4227800614ea014c0030051080620a947082f34744295842881db47448e9852b095e12a421783e529de003c21491f681cb13ec31c8688812f04dc6c740678a8213c49d540638256518201cc0450e39007e00f875d1bbd007e20c840d1fad002e23e91f0800b002c62e864900ce018c00280ed00722d1c0058593000e0d741b5828f01ca30bc00f806b262a1d6a00fc571168e001c00f948b02f210847c98d610a8a025a0bcc0070b260a3c24040e5807230bc62e8005000e00e40768593051e2d1c1b2800706de0d7461985f10bee0b6415d887480cf001407680390016317432a82a50c922d1c6178b9718b215c4030876f25c1018e39a803981da164c002800700ce0a5c01c80e50492162c031867325de290c50a85d718a503960768593000a001c033829725de018c01c84e506ca19cc122807504021e92033c063007203b495d859300de05e4033829301ca49ac2d6417980de018c07692bb0b260a4c07287ff187e314c2228c4281cb0394619406780de02941224063800e00140058c5d0caa018c11380ed00ce4aec0bc406798ba03b40058655054a19242f885f700ce0b4c12785990ece477c0038c331856565462742d380de00e412242278072317400280ed00164aec2c9800706ba0dac9778297003e244c32a83230776089c2ea862b0d7611f4903845f11d105e661f8407188500e6001800b18ba195400280ed2576164c33b867502f200e497782f924920b4c61942f981da3174005864900ce164c00292ef0caa0a9400385990ece1d3c17c83f9187642044098b1285f331740768593000a4bbc1b2835d000e0dac005865506460dbc113862b08fa01441f3852119c9089e0768227143d00e6001836502f20dac0058c5d0caa08241b784eb00de) (ReplayFast.packedGroup 6 0x94410b90130a264af45b8901b29163b0a289c0310e0e477c68b879b04733a0c97a9016842f00c402d8251042e1df476182c70e3a1b2436391df02261e6c11c90170a264bd4a118e828efb04a43bdd43d1fe5085e0948ff3042e1ccea1e8ec2842f1ccc804841f042e4002399c1291fe6160c01891db1e822fec369c6651fa5129e1638251094e1e6c80b86d32026179c2fa901b200210543e246d384a215c420d877d02261b4a2bec6652011129e02d86f90e02044c36792bd16e21c7480d9013082a0f4e2f79000842f04a47f9943d1d860944374944b1cfa3a0c1548b53101104a63998129042e37ac0188409080610348008fe32012512c9888e831e2604943328deb1fa606c42f78bff2035085e09487330afa01a412882171fc600fc1fe83ff2002402425392991fa60f4c38386e1a3be50ec1f5c659203d0f4e11c8b8d283a0b147618f4100d64d2c90a421782521ccc2be806904a2085c2539001080a402495a9311203e3c4c9d08362842f1ccc094804704a2085c80084052012485494c92b526223d047e9901f1e2600ec0a481a70dc1085e399806904a2085a094c73300d209441e98deb025240041f58fe3042f2424a2590171d06085c40b86f887d70fac3bd43d387a6208c80043d380621ccc12884450256406c1e986c923be1fda411c0310e66094441186f90f36210e2fa9016904701a440bc113257a20262f7901a8e67404c39990130afa09441078233081e101c200840b1bd640047f19009094e202402380fb1a2e01ac37c8ec302262e32404d013041e08cc7418733081e10042058deb1fc640242538041086a03ec42b816528ce0e2c23e83b68e6715f4034825128fe1b4e2a292d08517044ca128b711d8504a62be8251088e3b0c09490130a8a2f4c3698765284a3a0a094c251088e3b0c03581291d06509409986f90e6651c47f192f527ce405c145854b0f360aac7e9803b042a3c4c1858459a71a407a094c251088a406c094880908b21bf2404c0370fef1e6c2f39016894f15f41288139026e3a0c76182a9006e129a3f3c4450896400409b8ec28fc71ba43bdc77b1fe51f7625c80c9147d1dee12892db0ef61c1a3e4c071041e08cc3749013015602a42a29231051e070c0328f408f8b0f4c92285c88ad715ac104812b08421114a29859b1fe601643b68f410d9e1d6c04a8f1303664d1425190088f4f487492741d783ae1fe4741875b1e251e860d981ad1e261d6c7a04799801a474a3aec0b7085a16ea3a3c45b24ed1d161f283e7085611cc279474180661064992472b808a50a235ec3c3050a1af2369c269166918c627f86308d8b10343a0467b88261d1a315c05b265917ce2b592d88b93016c3ae459580861b4a2acc4cb0c5514e627e87c88a6f09fc2ca436d86c20db201cc559007114c62e48c6a89e3037c2784529a636348a258d3d519a10d3e2a9942a85630d3c15842b5800e0ad2244c0371811073613581cc88d3307ca5243ab8686361a1b6c36f06d90e7634c848886470a6ca1642d9a3f22d84427428d8d564f2209dc85d02760b641c1950d0416081c15c87f501b221a4104828d073a505c19185e90fba22e2191cfaf058e3b1216cc85d06460b64a8643238276217444185cf11e621cc17687c485b30e2c3fa428d8b8203048c88209185e317416485e910d504ee146885d0412082c103813b05b21f9c29b83830e8a23dc15c85e911a10b66103820b0faa1fda09dc85d0412082c00d820705b21f9c29b83830e8a23dc15c9257027617a49e442d9851a217410582070fee0e2c15c80e311310b3e16c801300360b3c12780a711110b6610480130036081c19682cf049e09641328271014e37ba167c013003602a4234428d90ba082c10382cf11e60b643fa838b0572038c3f1832d066a0a3442142d98a6214a4104820b0a7208343fa81dd0716543419182d9096217a462e43238fea0e2c10582070572038c43e83a1101e0de419142cf90ba1fd41bc820b040e0e2c15c80e32a1a17cc43e82cf06460cb445488368647082440d88c2859f21f419182cf07560d2442843ab8412082c1c983b30e521e7434185d305b20e8440b42cf90fa170433d839307660b3c395432390fa170419683ab0cf60c8c3d082cf8f320b3a33dc85110460e8444b4323865a082410586830ba60b641d08808859f004c00d8025041a081c010867b0c2a0c8c00f82ce8be70824105820705ea23cc43e87d106f20e4c2f987b107420b642e986830f4e1b1445783b291e7082c103883d8fea1f561c587d48be70824103883d10360d54196825904ca54343c085f32065206e40d95a6907b082410582d905ae174c41e48d184123ebc1038f9d022e006c09a8133200637b446890150bce40642a5923b29163fd2468c0310a8a23441ed48db8682007a468c40f26c23fd2465c0372656485a45ccec105923ac2458c065257a4aa4807475784121d5c458907104ae4362458c25104d2424a457c26504b23e2a444c209040e2a2c12882671c0121f6104820b111114de1cd853690bf22bc43e482990520bd4178885e915711c4a61489f8bd60b6a44ece0504ae3912444c3a311392026454880890db006c012886d10ff065c46584b890d7082c1068c5118a60dca423c4f903f920fe27b955090371ca4377879d0fbd1fa63528b408f7f077c3df47df825e)))) (q (q (ReplayFast.packedGroup 6 0x3a0c80b8439056e1752031c07b20263c4c01780c31f36018c80b80951fe649d40958125200203b6a438e82812b0244ac58ec280c7030c7cd80911d8601ec8098f13012a406c82c82791fa606c42f5827520021084031409580f6404c13a80c31f360254367876d160651e4800409580f6404c0618f9b1e2602545819000812b09d4210812b088a02547f981b128b23f4a061c0911d8601ec8098f13007603142a282691f5a030c6f58161202e1574076876723be345c3a68e83054e013421c85d50ba240042b5901a81db37ac8098269042603b47f94213818a562c7d641619bd603147d6901304d200ec3cd91df0ece03b4ac58ff281db103c43140c3818a3eb480982690186477c3b3958b01da3fca061c2691a2e1d343cd8e83054e405c21c92aa812302447cd80c51f5a01ec80982691e2600ec06190170f36477c3b3807b202602e4076c5450ade1662061c0911f3601ec80982690a8a4bd4741811b01660aa446540b9a5763fca048c0f100f6404c7898565012200d40178e831bd603b47d682c716e2044c3b280b91fe6111c3c79000812302446f580c301db09ec03787490425030e0488deb0aca03c403d90131f5a0b1c5b8870702261ad43b280b91fe6111c80089090f1e405c741811b0166030a05cc07b20263eb412e85710aca014c62b8c5909760fdc038858923c6406c16d80b902c216642f98541202e03b480f41619fa63eb403d90131e263d040d38b8912b2407c95a81d4817301c4142940b045a08bca758161048a0c54a7640918aca014c03d90131e26315c62c811f04ea02e40d881a503663f4c7a09009042e3eb45b8870d0d9e0244acd9001081e1d147f9849d2969085e13c945900f2084e9738ff30b16074205cc2750d763eb408f91e325763fcc93a8447202e10cc800407b9e2602e47618fc304263fcc3748deb005e047ca218fad018a096c7cd805323ba01ec7a081a502922fec42c8fd30d920a1c36f934726f5084e05c8ec30426083c800421381720dc2107c5ef03a3112c80d40b99e2602e4039806b00ee01d47a08deb1fe63eb47e1802f00aa096c38290092596407c369802f04b61c14804830d046e08ac80040b99e2607447cd94491f5a47747f980b900d24024a2a847b203e3f0c107824f05120a1c6f58fd3005e085c186822b2002084c2d6422b842e512c7418125011a084e36687230cbe0ce4811420f83a23e6c02980b920123f0ca248fad23ba3fcc0349405054e084c80d820f0a064004a2580971d063b3c6f5420f84b2096c10742139f8651247d680530bda41043329023015a3f4c0588deb04b2085c1d68948841f37ac025c04b1fa502e68ee8ff31f8607447cd820f1bd6315ca248fad04b63c4c0d9802f00b612fc62c87050e7e10347a0848d01261b1c08985c920360f4c12d805b01261b1c0898b81058a4c5c0fb81f50bce014c22a80b9050e076c94d814526fa14a205cc11317020b14a02937b070e084c97d8d430171084e1c3814501fa0acc2cb420f897e014c14480ad0072363ca2a83430dd23fcc3f3901b0bda189433541d19e2604a47d68fc303a24004a25943d1d063fcc1079009042637ac1418047012d084e154803b04ce04940d9805d1806023480f86c923be2e7432d8fd2841f0aa401d86cb1bd6099c092805d27fa0a047e982171319074678981291f5a3f0c01d8557094e147c80486cb1bd6099c09593fd05023f4c10b830903a211ec1f3804d1d060aa410986fd0e021b54367822a83a33c4c7e983091bd6083c80f83271806237402e81d10f223fca28fcf1302523eb42538fc30a3e37ac14193e68a3f12fc03f82670256107c0d988fd11c20a040ed44a7894e40247e1851f1bd60a0c37490590a063fca28fc11708aa00ec03f8267083e06cc0a2809525ea1b2480b91df0f35129e08b84551f861b2c6f5814504ce4bd4a2190171fe6152c155851e85ef15f47e94217836e06c480493111e2504a60628fc281f7133c36140c582523fcc10b8deb0dd2404c17b8ec32916406c16480c5022e04cc2cf8e82818b03147f182171bd604a47f982f71d86522c80d84a720021ba4809804700e2083c11980fb0f92107480442f7842e37ac0948ff3018a3f8c3749013094e400412882c716e21fec09187091d061c6c97a82f70aef0aac80b44a7842e37ac0948ff30dd2404c2b8854504a2129c41c8ec2894f085c6f581291fe603147f186e9008e01c41078233012e04dc41d828e818b085c6f580c51d8615dc8008137094d15de0628ec302523fcc2bb948b203515de10b8deb04a215dc3be93e10fc6404a3bec1291fe6085c6f5807108261f12253c0c51d8600fc10b8deb02523fcc128943d26c6404c80d84a70e9a1be48ef81130ece22c49978f41082e506c80444a7854e0aac15490171d0610dca6e40c582523fcc10b8deb00e2083c1198061094e3a0c020877d022e4d8c80d91dd202603ec06290088efb085c6f5803f02523fcc038877d20022f043e2d1dd20251df610b8deb094e3a0c03082c701e204a47f9825104664d8c09c901b05b64af438391df0f36405c21b8914894f018410b8deb02523fcc12894b10df2044c95e83dba6c6406a10bc3db2026085c7f1803102523fcc399811f094d0f6e10b8fe30aa200c402d85710836224c91883db202e406c289c5eb2001085e02d81291fe6) (ReplayFast.packedGroup 6 0x14dc6f541618cb6407a0aac02f1fc6105401f91fd1e82199432d9009203e06b42644095a0020484078802f1fc6105403f80b8806f00bc7f18fd3280e37ac01b80952002194c20a80ed0173050c47e4095806e3b0c03dc20f017100dea038deb1fa600bc7f1807520b251247e1901b01da3e6c01b9001287a17d47f99017080601742ba85a1243e0fba01bd0592036111405c402f80f637ac01b9013005e0efc7d6402f9f860254017803720264c44804807b1bd6055428a80c9097203147cd94471fa609645174155806e404c03d8deb01f70a24048409580f637ac3748037202501ee01b9013012a3d0403d943f1fe501ee0178037202601ec7cd94471fa602547a08bcf1f5a097c9889009036e081c20680fb1d861d6c74194a1175103ee03d8f9b006e404c01780951e822f3c7d6931120121034a238fd304be06dc7e185b1023e525c3864095805e00dc8099311201201ec7cd94471fa606dc03f817f03b202547f984b901921c5c7d6827d129e03b61388fc2812b00bc01b9013262201ec7cd944700fe05fc0ec90091fa606dc02891dd28864e749c680191f5a407c12f8337060a2d648b6817480f700dc809807b1fe6510c034407b812a00bc01b901326224024206805d006201ec7a081ad01261b2436391df243a4cdc2ba901b0fee3f0a03dc1291f5a00bc01b9013262240248fe8fd300f6116206bc051273902561338fc280f7153c0188bdf061609aca3940679e821d6c76140638eb63a0a029c2751f8500de0178051271a407c2a0805300c601ec01b8deb012a3e6c018943b23be1d9c0339515202e17cc80d80ed2502035a076c40f01af26447f94067812a3e6c031802f271a407c02980371bd600c4a1d91df0ece1bfc3c1830b08fa019c2119008812b00bc9c68063065a164ca2a847d0cd900de03d802f00a201bc01b8f9b0aca515413d822f02da02b201bc095201201ec0318053005e4e3480f854101ae00bc9c6901f061650ec10a80371d064bd42bb8fc281af477c3b3878d01710256017938d203e018c029854100a211f4a2a95151f863e6c80b82ab0616085437e91df0ee61d9c6c585c280f73eb4017807b08fa5154048c1291f3501ee031832d0b2600bc9c6866c80c7014c017938d203e15047e9807b1f36081ca2a806308fa0a1413c90091f8637ac7d6842300b6521491887650ed61db480d811323aa1b3c5b8862b1d863a0ca45875b0f420324263407b9fa6014c017938d203e1504028807b012204a47d6827f1f8637ac018809508fa545480b879b05561bf48ef87730ece170c28b859a812b01ec13f8deb00623f0c048802f201202547a08059035a2f6c35b8238812b0824028814b16ea06fc03c819d005213f404a8479257612ca04ac051240e2ed4904409180f601a413f8deb081e02e203dc1291f5a01ec6f5802f271a407c0288095012211f4a8a90170cc6030e33c90228123014c0178051201202447a0874916ea51ac03c852125ba0f9c27e84791dc102560d188350e923fca048c423035a252a03dc02f0a6e01a60948fac80a700bc12780531fa6018c7cd826f04ae37ac29b8fac80c715943f04053849e00bc028827704da09846f58f9b1f5a1cac2b2945502da08ba017c02f1f8500d695d8fac805f018c7f9807b202601a4804840b006a123401780c31f3615940298f1328aa025435e8fd3036a03b4263827b0ea61e9c7d64069806a12340318ff301223b0c017806b01863e6c2b2805300f6404c78992b5244e133c025901f015a150406b827b20023eb42038bd3257e493a01ac0631fe600bc0618f9b00a60244761807b20263c4c03492b5203e035c80084070069035e04b8137050a09ec90a8fd31f5a2e247a0403580f6404c0618f9b00a600bc0488ec300d601a402592b5203e15040318ff30ade00d42cd404b849e09cc025403581863e6c2b2802f00d20244761806b00a63c4c3b387650dbe035c11780ad01564b0418281a302663d047418149006a055206bc07b202600bc03492b5203e15040618f9b00c63fcc2b7805301223b0c7898c5718b2093c142827b1fa63eb4186823b05163d0474181c50a36066c80b81f7055901a60318ff300f6404c804840b0ade00bc0618f9b0aca014c10380911d863c4c62b8c5928aa478c04a84870d7a3f4c0da863f1e8203b413d8fad00d2471480d80fb16b245b40b0893f00d6029406b41618c360f5a07dd1f328a903b68f9822e812b030c7cd945500c63fcc03d90132012102c0488ec3005e01ac2b2805308ee407c2a0866d050a502c11780ad1e820c140d1860680c700bc0618f9b0aca0244761807b20263c4c62b8c59291612ec1fb901b0b223eb412e806320020254804841d2716402424684650d7a3f4c0da919d23e902562b283f70b223eb425d856900d6014c07d86c3015a123425182851e821d847e940638aca12ec8f1806b00a6025c09b842b050a02a49c580fb03aa12bc23291f7090d00be0618f9b01223b0c03d90131e26315c62c8deb005e018c0768ff3012a108421191e32002402421594510d8502567d68deb2026058419580950b12406a0b0cdeb1f5a016c809827502c103b66f580631f5a016c03d901304ea3c4c017840f01da0586800812b28bd03b603d90131e2600bc0618f9b1606405c93a812501d902562b8805b00a60b2491886af0a7e)) (q (ReplayFast.packedGroup 6 0xa3a000cfc3006600dc809802f1fc6000420d8deb08023fcc038841700b64022019c037202600bc7f1800108023fcc02585430ede00dc809802f1fc6000420d8deb08023fcc0198f9b1f864d8c20b9009006a128c7a088b11f5a16444194035806e404c0178fe30002106c6f5840127163fca019c0531fa600040178fe3006e404c2008ff30096105c804841b1bd600cc0e281cb1e823c4c90886f90226507401a4033800200bc7f180372026104c80084011fe6106c6f580710ffe3a0c7e18037202600bc7f18001083637ac2008ff326c6406c2a1803280a700dc809802f1fc6000420d8deb082640042008ff326c6406c03884172012150c0e787ff1f863a0ca638f9b0067508c06282a90dfa3eb438d859119520cac7614001806e404c0008deb00a600bc7f180011bd600cc01b901326a200bc7f180372026150c940859d1fe6012e01b90130ae200d2000c05d00023eb40378061262a3c4c7e1804b00ae3fcc01b9013005e3f8c47187670e9e2ddc80f865d0caa3f4ca46902280c3012c02b8ff300023eb413d8f9b006e404c01783511fc5017602580372026015c7f980011f5a00bc7f1805d04f60d447cd405da012012c01b901300ae3fcc2b7802f1fc61f7428a919f1e25012e01b901300963e6c1348fc28097093c02b80011f5a01bc01b9013005e01147e1827300963f4c80483c3281614dc064848b09722baa02dc269009601147cd4057806a000601b9013000209747e1400180ae405c01b9013005e3f8c2a18fc300023fccadf901b0a2600dc8098571005e3f8c2a18bd30eca56a41458e8280033f0c02d80011d85016e0178fe3006e404c2a1806124620f6a000cfc3006e404c2b8802f1fc6150ca45901b246200049ef405782523e6c0228207006e404c2b8802f1fc6150c2cd87670eca1d3c08982fb1d06015c7f9805b050a3f0c7e98b71267e3b0c7a081330eb64854789874b2011016e01b9013005e3f8ca758b85026640047e18bc11d85015e0178fe3006e404c2b885430b361d9c3a782fb1d061d941458fc2807b07143d14037806e3eb404880632012199402d8deb00c64024a0f8f4100ba3c4c0a4802f1fc600f402b8fd3034e114c1f5405d80ae017401b8fad288e3f4c51482591f85018e25f805b1bd61ba402b806300da032425c8ac680c7016c6f5803916ba011402b805d006e3eb405580ad05260d0c7e18fd304b225f202bc05d00b637ac0178fe300ae40241ff86e91fe5017602d8deb006e03ec7d6405780b637ac02b8f9b008a01747f980710b065044056405d80b637ac02b8f9b008a00bc7f183fd200217bc04b807a80b700dc7d6806700ba3f4c0178fe3006e3eb403180691e2606cc02d874102c101a602e8fd3006e3eb4a23809080cf096c7e1406385ee017601b8fad00b600bc7f1803304be015c7cd806300ba1c1c386874f0d9e2f8c0499009034606c40d58f131e82052c3819225203d018e0178fe3006600dc7d6840308323fcc8048791287a018c7a0405d80ba3fcc033943f1e81019e02e8ff3006e3eb40178fe3006650f4031cfc317f63b0a02ec0371f5a097c96d405780d200de0178fe3006e093c141827d050237ac7cd8fc31fa600cc02b840308323fcc8048791287a3d0476181ab294e1b84364405780ae3c4c0178fe3006e09f47cd8551050637ac01982811fa63f0c127820900c63fcc02e84891d06019c36491df0382023c80b90010bce140a033c02f1fc600cc38e84a500cd023e0178fe3006e09f47cd8fc3050637ac01982811fa607044214063806e0a0c6f5827d1f36018c364874f23be07dc01b827d1f360a0c6f580952001018e0178fe3006e0a0c6f580331f86093c38e873280af00bc7f18037050637ac01982811fa63f0c13e8f9b049e06c403187010d9e529c761877b080632ea01bcfc3011e3e6c02b94071bd600bc7f180371e26047c1338ec3287a3fcc201805d0ff21b5c0b08fd2811f015ca038deb1f86047c3728ec280c709ac0c2405780c6501c6f5802f1fc600dc789803d1f864934761805701721cf436894a7011e09c420c82f681733f0c05c8843280e37ac9268ec300ae018c01b8f13005e3f8c2a4947d2012196480f8b771806100c7cd8ff300fa512205cd4071bd600bc7f180371e26400420a80ed01863f4c0e68f9b0dca4004a0380ed01863f4c6f58fc304e200bc7f18415017103b68008deb02563f0a061d4071bd647f47a08059005e3f8c20a8063006e3c4c01e808f0d921d3c5bb816080c7501c6f580371e2606c40d28fd323fa3d0201bc585006e2c946f5403780c640040178fe300fe00cc20a80371e8201640618f9b288e5124a348fd300ea407c0d586530a9a023c9bb86c8818700dc7a080632002030c0aa8fd2818700bc7f18415094a1b243a78095805e08047f14037806e12342c28079012a46cc7f9409580f251247cd91fd1fa603b40178fe300c6400420a820900ba075c04a8ec280f70744761406380c6402432c901f0bea405c32f80c280c705b46f5802f1fc600dc24693431fe6100c2fa9017041203248fe80791fa6512403d80ed036e3e6c761898900c505b601b848d0b024e248048515019100de01b816d005e3f8c8fe8f4102ea1ce48ea8665201210640d684c683ef00bc7f185f51f86405c13385a082eb00bc7f186650cb640245bc901e82db) (q (ReplayFast.packedGroup 6 0x8e43f688b508aa130411687510d82113407c94d710f50ace2809397234e077433982b3078909ae9cb91a703ba07cc13588cf118e19cc27b83c50d464c2ca9e82b38eba11d20f9c17d03e60ab6450817d09ae1a94288845b113507ce35481f309f20a34a69880083e720440f986a90a22135c44541f388aa0e640f9846108b61f1a155c6a501f509ae268826a851713d4355845b0a1d09c6a9f8449025d09ae13584f502fa1fa444d426b8d5213d4286425f81fa01ecaa4406189ea01820bec25f2a3a097c138828b08c255640be826b2a3e2072145c0670ffa05f60be94f709ae1faa0bec17d04e312fca7b417daa3e1184aac8271050e22f40be8818850f118406d95490d4a557c30b427188c2099212fc27104be135c45d425f80ce09c426b825e84e309c4352828708b61442143c7c70fca22b435280fb0516206213ac4f52a8d09c613884f90fd2221a138c2710f821f1c3d987e909ea09d43e7427184e21d1c45642718346021c22b82711032116c3f4828709ea130440f428787920f2c14342a5800a13ca145c39108ae07ca143ce4f224e095c885427987e6474c290800d07c909de1f2876884cf1a7c1f994e704cd09d6260817c84e71a5400a4271872207ca0dfc38b077203341db80df037d09b61f183e1001a50520f9c0f503e509ae401817d0fa5099e2ee852684cb1a9411b425f903a12fc12f84dd0fd5097e0be84d1118d095e023825180e202a20bec22d02fa2bfa124c79907c508ee1c583b9039a0eda11cc825051a201211bc4f90a1d07ce1e591c903e508b61e58183092d08ae10f85ab052d089e03b92b2842f06149e080bc8427055c0c2420f84a60994833420d886653ba105c5cf23450826499940a840f124c2478f64809f013c9bd42019eca3dac2478f6883af0c3c0eb41f78c12413a0ebd2050431074609992fc80af09ec39540138026015a025c01300950736009875a8383004c3f941bf8026204a001c01300050616009850482ef004c74e4175802631fa0b6c0130ab5058600985468277004c29d4129802613c208ac01309c90436009839c81db004c24040c980260fe2061c01307ad02e600983ce812f004c1dd409380260be203dc01305a5019600982a480bb004c1fd402980260922012c013044d00860098028803f019497040138172008400f80128043043400980210d4e01ea010c8850171007e10482070cc2486a00dc5d71089004e3dd80b90412081c01280130036007c12c82652065007e05c8209040e410c12890768037006c10480b9040e004c0128021003e1f6c094889500ba022c12c82651bdd007e01280130036547401080b9049e082c10387bd10520b3c00f918322e20e1c2e78cec804302e41048207075a21e200dc0250172220c17782e90276030c43b40139106024c01280b90412081c17a82ef0276030c00f87f50026006c23080972435006e34a87d08027004c105801b004219cc1d1856c818721f44694093804a02e4105820711060bd417782e910aa20f43db402581da058401281150c72007c268834310d9009601280ed01860d0c064801f11a5009607680c30172093c104801b040e00949898df0804b03b40b0809300360094327866510fd01ee05c807b1105058644680ed0126058400f8343065a220c3e68379075e1ca4377880f15fe1f620b0c0ed022b024c06180b9049e082400d820700424c4c18888d310fa045416584ec82ab11840a141298172093c009801b015a547405540ed90ea02e2049c88f018603b405c8209040e1e04009802509f203eca69817701260c7a07dc4f92a5503b606180b9049e082410380ed01924b3c469801f06860c7c33287af1be103b6012801b018606fca4092dd0192055446940c98172093c104801b040e4c4c18840c38172082400d8025040e032407680fb11a6030c1aa82df0342067457681290386193c6f841298172082410387810c820c9c42f903502523c52061c87d0172006c01280210f7e065c0d080e5022a058442f80c305963b42061c01b0042045405c8209040e070c6f884ed0bde050c0614161841a081c1a1832081f703b400d8025003e03ec1a18197033a0556268831e81f7007c106820702aa0c82076c0b9040e082490d820701da199432c83270f7103b605c8209040e03ec78b903920d209541298e1901da427a07dcf0301f6081c7a281a902c103ee07d8161035206d47a84129840e0c9c094830f003e22020b0c7d9021b04344474129817208248378253214903ee05c8209040e03b407d81290cb60bf2094c615061e083410381290fae0ca40aac3890fe904a61a1810d110103ee0d481b31b8903b605c824f0026006c05580ad0cb654741a18881061e189a064c0b9049e0824009801b040e3c6481f87570d5a0c4432d864f0f56437c187854f0c1218643c386e3015a502c0d18f6302921fc2062c39722f902e641b80b9111d030e40687b101f21eda05cc8db1151025e46986650a210256817809521220954733409584de095c70640938026006c010801f0cb219942d340918712433a047c4f509a21fa203dc3350fb101a692184f280cf13e4031c45b0ded018623284cb096d017610482071516222437d405b843e304202bc55b0095014e76288a31d09012e16993a2806f1d2492d40358c0616d430240338d4a5362017c295008a) (ReplayFast.packedGroup 6 0x1856197884a8c1f16048e846078f6a12122f9c2ef05ca286a1cbc3972a9517ae85094b92069175610889bc8ba32d64a9a8440873f0e7cae645c98d5653622e1c0f701ea250a2dac29905ca55aa062c29905ca175c06245b18b46032415f45ad8b52030a2d5c5e1134e18dc672453789fa14da2d3c947065e25722d0c5a90b9a18122cfc359054232d22ced4772b49162e2c583f28583518c160453ba7f614ea2cdd10d229610647284597a3a20cac509458b8d8616022c4d50b0eee21922c0c58925760b6a2bec3150771075e2a781d68aef060c4f24199aa6e05940cc457586620dd41d7456f830627822b6c5dd004903ee34c80fb230115ae34c8b11190d0d4e0c188ea85630ac41a9456989c2184a2b2c7290dde32f2110c221052d156e2ef8b68818b03e40624549a35a0d84a6d85488a9b0b8ca2b4549a4ca0e1406c87d5291e1dd2264c86f0bfd091612284c88413070c10442cf8d320b3a253c391094d085e34c821683a301ac0e8454784fe31da0f8c39103e114fe0de871882530adc094453b8742216a29bc09703f90ab627e82c901a61cd20f5c4fd055a07ac06980c704d6025c0fd41eb89fa0ab40f5852984d61cd20f5c38902de07aa293ca6b1525121e0b6848685873c0c7d98fbb05863ee228fc64b0cc612da1fcc30307f1146e8f18b4d0575145e12282b88a2b19cc3b8450588ca144c28280a88a27011c02184848a0b01b403894fc843f087c148450381ea03dc4eb42bfa7660afa27bd43f096506d60d58db4833f067c6da8ddb036a378a278c857256102160428a7a89db180c01a85e489cb118c67444c980420c5405e44c78846105c71944bb88ca13349e344b581ea03dc4e644af8c0618042d180c886730d0419c44a7872627b2252c4cd08ca13ec31c88a50d321a248c384b2893b12dc259819126c1125e0239364889f113c24b84011015125e7f5841b1bbd113e7eb8fdd081e3772068c44f01a20082245d4552a2a0b02244c38b076d12068b6846288f702ec2144477843645c223ac315057d11665d6950f1ac9113e227802088a7559433d88c921f9113e1229384843b0a6c1c5821c831706440c54315819a0c52226c0a9242a01ac0fd444986c24c6c12244338bc2343a0c5c18b00410fee0c5815703a90fe6122837287df03341dc40b589aa0f4cab8818f269214e403b8021016a0ee21f5c4b5298a12da1ebc24105210dc600c800d02f50c7e0769584862b037c01043078c1e053c23840fb96aa17841d185af0d3230b434586330191017e07d805f12522b5418f94f9062a0f5c1b8883f09ba1a942d78349060e4db4338866f0c4602e4061860308b6540431e43d785ea0bc45334371941a0bcc51b43078b5e0d249b68671060e19ba18ac31507ad0c7e56a805f29f20c7c56a80fb00be24a41b882f509ba1a9441f82ab07d626bc4b989830d2a03d42d7834924b90fae8b691bb15e10f1611f809d28410dde2d7834927f10dc61b889a2863f017c56a86a509ba201c1bb831f07890f6e06485fc87af294c1768a668797055c1db43bf90ae495a07dcad500be53e402f8ad501f620fc1bb83d7077e0f2a1ebc4dd0e8d0f1649484dd0d4a1444088845b077e0f121bbc4dd0d4a0ddc28840fb95aa017c49486a501f604441e18eb282d705ac0ea43d38716520a1e7c3470e6d0f261c2834724a50f1676283c381ea03dc4e942898b9e4e1a02fc28915aa017c1e18695107e2b5a1e1cacd078a017c1448ad5079e20fc530892905e60f0c35f87290dde0f2422d93cd0d4a24a44fa845721950f3e56a806715990f2e3528fc4833b0674258814b03c90f2662489fc878b2b348b6899a87870e4c1c889fc877f1a5457b405f85122b545668a8712524c34033805f07771a5456b405f85da31bc697872900be27f20bec17d0d710e7e0be86b2856705f4948428992ce0a244cd428d844e180a144cad512520a3414491a7056602fc17b811113d203d40cd8ea7274e2b5c0438457025f04bca59812c85130a3456a89f115c20a24494883f15ce0e6462486f50d8203d41918a6708b62b6c22b87ad146e190c2e9844e85132b54570845b12520a344f88a8f02220e7c3498a8f072a24a40798adb010e115c6d68b07015e0c5453385cf06a20a24302439f81e6116c0118ae70d3e3bc422b8ada873b519c90381e4851b2b54146806715c10dde22d8ae086e345b45704115822a35aa1a8c0e323cd0ce62d791f2860f3bec1834015a34a005219bc0f305da354a18ac2f31209006e173801a86231a9ca7f42b3a72e469c0ee867309ee0f141cf86a3261654f43ae82b32a7213ca184c38529c50bf622d8afc85f70e4c1bb94e505ca45ba17cd24b1f190bde355833c85a711ac01242cf89b60d0c42791f90c4a1594335867101da21042d785d90a622d82070c0cf01c20082165c56107c10636aa480db289e055c0c642c989fa11940ee81fb22f21cd404b836526650ab6236819302ba4e5210bc5dd01c906360f4835504d607e439a818d042e0582135c10101fa008211cc16703ce513c11c425f85e60e448d286be8473554c1ab80cf1b020584010835509b647340fc422d874204540fc407b80f6079210bc4e3042d07ce080825e82fb22440be82ad03e608b4445880509ee5352116c1f3070a09ac11694e3119908b63548b65070a0f2c26b953d0a22))))) (q (q (q (ReplayFast.packedGroup 6 0xe202ec315057100e6029805f09aa09d4029805f00ba0a6c1e9916d0716079c26a80b50c7624e409d918f0576033401c84630d8d00e6029805f03160fec0ec802108c60fdc04e8039245e0afc6508fb0857f0b8456e40b580a6017c8b6838b016a12240ab81c9125607a418a831f09c909162f382be816b014c02f83d309aa0fec1f784d5031600849a481d907e20fda02ec05300be01743148639016a0aacab7838d048a0cb41a4892b19062afc74480ba848b014c02f805d016a04ecab783612ae250341c584d50de611d205dc37907621ca43ce868115b102d6029805f09aa09d4029805f00ba18e41d3813b0c760f4c8b6838b09aa04441f780b50c96193c05d8245076d02ee1c581dd00320c0c7d285e508c617ea05ac05300be062c1fd81d90042027491780ba80bb014c02f80b50222014c02f803300a6017c05a83d307de062c9a484d52ace0e2c1db805d00e207641a4832d22da0d3405dc92b190602ec55f434d80a6017c26a83d307de062cab3838b076e01749a483f100e207641a481dd09f6145434c846b0d1a039433380c906c2470a18fc19100ee4d2205dcd33017622fc151ccbd0dde0de46224245871607740b1815700ba13bc1fc40bb869a15944fc405d82c6055c1224053a3060a8c05d95430546201c26e848d0d4a54ac28884e108b60f2c1ce805d063e249c1d28af523a64e2c361869502ca014a1d2cae915ea1a543e1900a863f159c151405d85461a94a9584e109ba144422d83cb073a201c05d848d00ba0f142c58abb15a21a544928ff51fca3f1480582f507fe28a2151c0bb0792045605d8abf022a1a4c34a892b074a0ef456c85e11622129c15189a70bc6138c31989f90ba2024c18f85a924a227ea1dec39115b20a8c9178b3d14c50e9608a8abf0d2a02ec07d8ad8822b02ec567811513d602ec55f892b159e0c8c12f8a62866f0d2433540bb81760cdc8c18a7c866f53ec1d282ab066e460c05d83bd079e45b44ed871f153d0f3e1de8337074a460c05d83cf0d2a1c7cab689c0879f460c26e8747154d0ef68c180bb12390cde1d28807230602ec55582ab074a201c05d9183123e0cdc4ef43a581762a941c1c10912550ac69c881fd06aa32c205dc2b105562a241d28383125602ec34a8a6301ee16d205dc0bb15b10e968b68ace81770ac405d84ff074a350caa98af287070ac41e78abe85630ac41c186a52a56138426e851108b60f2c4fb438393d60ac634784db07062a2434784db077a0ac41c1c6a52a561444270845b07950ac61c883a906fa24ac41782ed0e3e0e0c6ab86930de22b6419684db02ce0c1491785af0ce219bc9b686210c6e03b42ec83db14c60ac456780bf28824802347c3bd0d1e1acc40383370d4a0444480869515311ace54483bd066e1a3e1de868f0d961acc48b46cb8d2a24ea359c68f077a24ec49b916d018a242a347c80712550ef61de94f9077a159e35284dd2a561444270845b07962b7a24ec2e714c90ef6a7d8abe87070bb41c78c8b1aad0ac638882b0855b0d540fe420b812600942d485fe82d70374105415b82d6056a085c2ad02150a7614e88f085a732f4560429d81ee2742073c2bb057a159c14e804d086a039a151c3a3134e17842f191930c66024c23182a2842f18e49bf40e581ca176410b84fb0b520b4c24e436da51252ec0f2431f8bc60db418f429f83165514010415f8706117ca7680dd0b9e29c414f95190c0a0ef4347815e85471a8c24282a30b5e16aa344d1d3296a01dc0fc45dd8bba180a1e5c3cb2aa5042e86783552a92036c085439f81660e7a0afc45f0b9e057c3aa449d8c72135424e80e48583519c160454987220eba293ca570a4d131e25f84c6872b1a9c2a441d787220e5201dc03b03ad0e6635981da872b0e641ca8a928b7f178426d84a70d32138418f85a92afa17f2242c5e10d461a642138553063d09c6377879d04e10f2e26d8167252a1214310956882b708b40ad81d48177063405d8115a89e0f2c0c4811502c10f2e1d0822d03fa055c1e584e10d110db61b685be894f1a64aa644278bc21a6430042a1894e0ed2065c2f505e625da05ec2a101fe109c06580bc8d934d5405646c584aa3e7a2c4d50b0b121ddc36287428d8f192c43046c1881244d235fce631b9a125472146bd8cb20c9a110c0a1044115562aa8d12836b069c0da46bb808a51ba053c06f014d1ae636c823c8d6f149460c45c38b86235235ac4cd1d791ace0e681d88cd716bc33844c98c02180c1d5c5a3012507ce2d4866682bf17942bf8604827b16bc755410b83e6057c0fc927f027900be147802f0215063ea4a84c882d30e1c1d5415988be043434c85a90b96181204fc15902d205640c7809f03a508e6020927a81774b3c0c493b5102a13fc33981df04721e5405d84f308e2149408643ab8686136c31283ab0cd619c417f92468513117c14446af872226ca356c45f01b60502351c6990bc2180a34fc385249517ae2f590350b264fc4a5b90248ba34a242e842ad83e60ab231fc4c70c7d1a261ab81508343004400681a0898f1a24263859a8d13104420e841f1c6d19b68038de703663c42329cf0d1dfe06b46da46419ca253cc2058e408c7f38d4727462b80a20f92313ce5f22b2098c8454623801e003498f45d5938e17544ee45878b0e0092160d4ef05810566ab8815904d5) (ReplayFast.packedGroup 6 0x1a641d2417182e20a8a2cfc24f04e905ae14d859e82bf05ac0af4163894a099a0abc15702c501d608b807489570ea408a410b962a042a11cc13304710b7e08b82de819f045c067430789560c1a2f5c557244d16ae12785ea853f0e8c2d54175853e05d2261c29f098517ce19a85a786622872263c5a7098e25222f1c1e5008645fa252c4a50d365362208c411003517864f5801512d1159e2b389688baf25844ab861512a112962528ad28b8717cc52a82e9141d13eea2a83c689ef4ae423284f6894f006c25f9467009a10d41f3855709f5115e2218491091e3d82228c4a71f0212548ad43979eaa110c24990c286133ddc89a849322810a6607a80f71369021e043801a8517115c00d412792ca45b48d380db0a6a0c2417b828b0b86017c4b5895312b2251446f82990bae0b9c1cb87150e4e114400d4125824e04946cf45d1878e522c301451785e629420d4c1a914160bcc51a41a985e20bd4532419f83b6067c4b240ad83a606a2008c011003202b2032c0650a2d14ae295801a85c30b8400d45cd800e478ca2a842b23d116c66f2805780ae0c9a2cdcd1f1ead16262ae92268aeb4d0c99882d687db0fb400d40b18d5602c22a3cdf505523682092c12b024a3a52295c59b2ac6389c20490e08117022c00d432f80720cbc4b6446b88d6006a28ac3cb07cd113e227801a820b0414a6885150d5a2b3a28ad4d1133910ce7448abe878f0f1c00d43fd8b12006a11dceb304763cc21f4c5c70bb218021e8c34b1bb50e4e2e783da826f1e5c1a78295026e18121bac3f30a5a14ac199d1d3002e006445541a9835225920dac3d1036a0fa215fd09d213642640cbc3fd003503ee271850c807300e419a8333155100e651c8331144900560cb833106ea00e41c881ed0752045c00a869501f615d4357872900be1bbc21982be802b065c1c8801481f700e41d48e8901f606520cbc109154900e60f683a9022e042408880f5007214547594039872248fc8d28574803b53048c1803880372b2400d94f709ae2b1200dc997003645b4561401b932e297c00e8ab715920c24565853513c6248c17b801b150900765618923003a4c34564401d95922b2c34a86a51586007422d823713c500760118a85072631243778729003a297c1918996801300248fe814f8b9a4aec235403787ca1de41f140098b62070c13f8009006e13f4951940a801301e413f85b10a8e070c0a78197001202ba2d8d3430b62173693b8ac88b6347f4235827f0411098699f82610edd16062d785b08ad30e0c0488ace86ff0de41bf8a688a274b3c03993b489df2aa41798a5c832b466455f41938ba6472a0c2c10109fa07ec0c981850e69040627e8101032913962c083f688d7139427d84ef0a26390a1a2cf37034a3c22058c39b07820d64058834508d615a423080b10a2219940a292f50c0915a602386c888d702c41a2839b07820d5c39d94ff235a534423094f72ab616d432886650cba135c0cd858b0c0618142ef856912ca26a41e38b250b9a15dc2358413080e3db22e6cce1130115a630b8569012515de2bb8acc8b6b08a49448045028914ee1d0838b043a14ec06445a98b06558213bc2770ed201448bb423b847632d22cdd0e321d6100c715456786622a922b2c5af015d15562d185a9053d14a69f78a308a2b2a041768aa8865f2584197895084c7098c83f82552099098e13782632051144e27d84071cb913ee27284ef083a101472244ef8842107c36044e58c8253cc211840d2251133e7e58eb5088e3f22263c5a7250e257a103c20721e1129e24784911f11114e26b92270c460f9a1fcc35523c10f1e1fc84530cf60f1a23acf3f08ea379a1e9cb7d07a511d60d28f1087933cf40d28f0e8653518c194855d079111ae7bd8f7707fa3dc222cca2b066a2ae21fdc1b71e7506a632981a9034a06cc79d41a99bc606a46e143f988a60fe420a83fd1c890fe671b840922010fc6135939087df1a6ca6f421388ca11b40bd41c18c4a45da09bc1372769058e0e084f90426058c29443e987a2370c0d88efe87b7116c30243d397962c340d28bf6879f079c1a543cb8aae157430243c980a20fa21dec35725910e96319861d0f260bfc33483550b5e1552053c27f014d0c7e80284911fd50be62e6942685bf460c06742a389f24d4c5f48002853f19d433b802484eb526c490425f80e246ca10bc6e91f91079ea8e899c8323418c3a4909a831703c463140e585de515a070c07726e1033e029805f09aa09d403a8abe8177014c0c5805e80eb014c02f84d504ea01d434c805300be01d440a80b505be55541aa838d01ca076410b832d06920a8c2ea82f880eb014c02f84d5016a033cab8956f08ce3304a06835503b206440f480e10de601ac18f8075065a0d243278629251202ec6f8847e832302d4029805f019e062eab78355196255c2067c0b500a6017c26a83bd02ce35940f39553175a097c1ab804d019e0e9414f818b00e206443229348877b27eca488e890779097e57184a513f23a2412f8a72877b32f43778729003a29da1d2d44f03a60794067818a869b02dc074419182ce1194aa984cf0a2611641fd81d503220382181c43528cd0b8631f84c705c2166c20a911885c31084a8841279c2242740938e8c85a729a4a368aa883b325040ec42bf85a627fa0ecc92f121a0b9448d40b5a9f6)) (q (ReplayFast.packedGroup 6 0xa6604e80ab194904ae73584171c7d048e73484171c7903ae20b8ddc815709ec15582df12f60bd416f845b133d027615582df005e045c05583bf04f6116c13d809d0a2202ac08b809d01d60e64055802f022e0274075925700ee198423540eb8082363a055c27b05560b7c04e811701d60104055874710ad047e08f8edd1dca1004779411f823e3b6420b8ee6823f0ffc2058ede81d704ac13d82ab05be0274017811701d6215c22d8ce881d70a643078123023e045c0758b2912222cac2358e4107fe38cc02684a70aae0f94218845d055f0fb402f40eb822e116c07582af1bc60ace6ef83ff1bb90a6614c82f5096904ae13d82ab05be027408b8da502560acc22d885705770aec15e8419081a108c76c91dd1dbd0af676e841b08063bcc8ee8ee48577512c3c7852123a20aec779840f1dc90aee20684231dcd0ace7768419081a108c76d8ee31dde01349ce808f2b050abe14d84350a36215c1aa8712855753e413dd4fb022e09861c1822d819e267204ed4fb0139014e029805e84574bd42e8409d89ba02720fcce3d032e392a0e7d1152262100c72c4061816e01820e3cff908363f620e2ce49032e395a0c4c295052e03069a184fa813b06540c4809d018106f675c840f1d7d03061a4942109aa136c11585af06ee4d0c1f380c11bba37942008dde8313045c26e8383019e261417a89a4813b137404e415b9fc23fc420090108233010402283bc813b034408b84d500be02748e983ed09ba045c1c180cf039e3f2408c8ff5075a269208cc383039e072c26d86551e123f247f8830d156503961a480e4805f0aaca7d802f05da2afa017ca89055600bca7d80d199422afa017d4fb162200bc23383a10b5e0f141a4811922f207e42ad84e1031246cc3c481950ab60f142d78377236a03442f885db19d206f42ba848707c504661a485af08ce045c02f8b11005e0e84083811905360ddc1d2816102b6231435b80a2823353ec0ca40a387ce15d2017c467022e0e0c1d0805f00a653ec26d8689023200bc91782af038e19440e780010127370c24a8dde805f045c233805f00a6136c1d08689023253ec1c185af06920abc14583ed1fd6377c7f381c50396028c23181f903fa08b479b84e102a20d5c180826109c600bc220918f256a51542778ff106163e42017c5cf005e09040494261886a10dc7eb927b0a860a6c13082bb04f63e8a157c3ed1f91046604489850692030603f85af052e51540608fdd08063faa060c40f08363f5a046c2f51301015651682f5157500c6159958305663e3401880550b06474400695051c26154401f92bb1bfe50fc6e2864f1c46023432d8e20811b15ec0fb878b0e9e0f7202ac58323a20034a8292bb287e1064327805480c310b421440559ea6419485a82550af6007c385872503ee196c85940318566160c8e88055257650fc1cf943d01821194217864f0062512c32d8482806301842468f8d057a131401886610cb6188c0d6895706921b1450740319f1a00c4157899520da405c7ae811904aa06b40469245003d13163cf8e8b1d2639e400f81ad0c821c2a1cfc0c1073e107c217c6610cb64ce21cfc2b32b060304159842f0cc20e7c27a8508873f0e7ca458600885f1234664813f0aae05dc026944307ca0e048338431287e4bc459c8f572192131400f870f0eb104fe09f841f0822384a09fce17083242b2060c2b30bea160c3278661085e385c71184111c26152c97a855302ee17040608583027d10be2a981770b8203042c1841f0832432485692f50b6604fe09f842f06560e7a217c7cb2b1213d421794ee827f089c08e813f125116ce24684932aea3d5a2a5c48d092655d46e242b3856617d432942b38cd610343298f8d040638742a5864f0cc2196c7118e251c42123c2bc86090bde387c2d9867f056519ae32985f5217e1984862865b0cf24302329c6531c2e103485c4653880a107c70a439f823a04fc49541498292016408c839e8c834754262445d89ea47a2124c4d50491114e975801e887f00341f3443da7161b0c0a1420788ba10f421f855d08a50806100820721da125487d42078922081a31fc4510d7d18ee6ed8fcd035a3cca07bc0f7139518e65b089b68c6f014ca7a805e8c473d7c7b141c38ce219bc0e186028c43104472f44c38bb6130a305ca390c16254230bca8929ca2b6230ac6af15a9182e52386af137917ee4ea86af1535177e57d869515c9161e39894c9251907ce2ed85df018605b40f9450b87da114477241c98a1a17c428541c38c16161a072c0830386073c0e494f70e8e03922bac5751fd640141ff8fdc81cb1a94a7a938b00be2314322864f0bee039411a85758aea102c20b8fd68aeb3fa42008fda898303d41f68eb8863f42c485e83ff21990a4e857840b2155039618f8f3c81070d1c041892b01ca0a4c0f340e5957e0d0c5528a3106864fc40728a628107045c0418347157d020e4ce892b021212aa00dc0830035106620c801a8837106c00d4417882e006a044c0890035105620a801a8827104c00d40818102006a20fc41f00351146260801a881f103c00d440d881a006a205c40b00351026204801a880f101c00d4405880a006a201c40300351006200801a87ff0ffc00d44238846006a210c4210035107620e801a853f1a6414f430988a20c221d2d1cf0ae909862b882608547) (q (ReplayFast.packedGroup 6 0x4a24082853502720d2c6ed81078b0e169c14c407b92ca14d449584b507a2526c14c40738a6a074413283b909f212d4158836d0e6a01cc261817111d2041c03d84c51b363754154890a898b259404588fe82e309941dc81d1056212d46ec81e503d20d540a581711f6610642018fb907ea3ed2261c26503a212d44b28535005e021c6ec42658a6a0744495802f08c60a2c7db41d192ca14d408281d1298200e417185c30351074627c81e903ca1cd41aa80fd0006010ca8b413983a204e40ff93910a7e0eda09ac13504c9120e1b2835d00060eda1ddc3bb09050ac627c82b08977426c708840f214105c68f8847902e112d625a806d0b2a4bf40f244b589f24e440fe806b06aa4c02171c535020a15a451c8a6915220b8c169836d1f1902d68c180b4894f530447c449d881a102c1ff8dd91f764e7c7d943ef8a2e12721eec3ef1ca902c6058911685670acc20c840d1fad00fe01f83dc88a715ec22944838906443a1f7c3ef2221089e11390ba890f4bc4a7342a58d260a92241d12b0806394a220cddd08123f5a1ddc3bb032e102471c43bba206105472342879f723edc2028fb480ef11040d1807708c21a9421e951f050e0e74a948abd07760b7a233c5af023901dea8f8287073a53dc3529397269e4994a6d866506e24c4c03b40e18c0603841e34441aa3a110203bc4612982050c1e3807701c216a48d9444192ca547c1434335866a28ba21cc62b24fa0bf629082fd002e474221bcddd08263792218cdbd080e36da217c431085e10542098e2e8863438c715841b21e910be713842121cd10b620a8fdc88533dec20a8f7087df100c20a912c87bf0de434a878487b30f6472f43db8cca1af21ecc409226d0f161fe936506ed09567a58dcf04aa3d3a1dfc3bf032e102471f43bf9c9a105488441c5838a44bc72b840322250ef68a884151ccd0e96209841b1ca50e7e9b494e70d210e66922856286ef0ddc1cc840b081e397a1ccce47084644da1c9c3ef0cce17dc35b862a86ef399c8ac840d22790c7e6f68fe508063fd218bce71228a100c891430d861a397c71c84171ccd0c36186911b0846447a186c41b08324562150cd7d05410c2e1858e471cbe0ffc71c430b8616446c206910286171064201913685ff105420f911a838b071488284091c75071620a81c485fb148c1ef8428838f071c6f042f59bc6102c6ef40eb9bca03ac6f142df9fca400c0cb8ff4857b519c11a8144854f3d6c7ab841d1eb104fe09f90af218e105470c411d823a0a9c7ee81971fd50a9e20984071fad0a4e7e48fc708023f3a146c5c3152229a41718a388497114404381ba8473053c4dc4211a1ea438c20090ea840f084417185aa82bf47bc5444127a16e43142018e24823b3f9c7ec84011ff102c672d8403226502764b3896929c20274058895c813b25a44b2845b0d5614449cd934f05fa49c433283ed015e0e4c1ed86030c72172c9b483c7013a10e40069477023a092c46c88d704c6151c6f840b192d21aac4b2815f2996251c4b4896508b61aac9cd863901624d3c28882fd024e1994103843d12a60f6c21c8211078e08e4757427b92d625a49868964844f386420190ae842b0c7c1498401082e42ea0e0d271015d06a61a58fb082e70de41d740d18d2a2be2065c3a116320a6c1c5853b231d02362b38abe810b275417589bc80c70bb434a8a9c80ab01540318493092a3b92031ca191d5101567748ef909223ab2017c02f0156018c0428965010e376c065808515be0154065808c80ab00bc1a580d101560154674808512ca04940438ca527c655640e685771b8504969308663046d032e0178117019609ec1c1834a81cf0f2cab440cb815600bc0428965010e018c1e884d701560154674802f010a25940438063022e189406581251c5a23bc228817300bd032e312830509ae015404281171f52032caac805e819700bc0428965010e02ac22881c1042a0a9c0d44055815600bc0428965010e09ec113805509ae0d2c7d4811701ce017c0e080cb144d07062288e0907b21d248fe864f0c7d039e26b8fa90c4a045c0e0846502e612ec13b80d7062e52fc07381a88197135c7d48625060a021c08b82f305ea0854228805f038211940b984bb04ee035c18b94bf01ce032a10ace611bee153c10a86ff23be1e0c3b386190a3218242cc8e630c9e397213dc063005e02144b280870156376a113c085022e118a042c063015600bc08b808511820e0c1e8409d88d60f1c26b83e6810b02ac22d8ce9010a522c352808f0519021608b80ab013a23a422d8ce90d4a09ec03182ab015633a42968cb90d4a00bc1a582ff0c3a089c1e38b61057a289c178808512a90af617982f51409089e332864f2b12184a04ec0ab08b633a4031802f013a0d2c352808f0726089c155409d8d4a0272155cfc91f9610246ed409d88b61c841c9857f015633a401785a1013a021c15e82df161a0aaa16fca2705d62a0a15ec08701560bb417a8b0d14220aae16a84c2813b258c17a894680c700bc15589630156027415e802f022e0b7c268805f010e0aac03184f9033615bc6e1427b899216b413d42df857a1d1c04e42bd805e11644b242ab805e0bd44a383ad013a02ac04386a51bd90a665139287153d09ee2e886030796030a055c117005e02ba04ec27b241500be14c80ab013a00bc08b86dd1959) (ReplayFast.packedGroup 6 0x16bc077810501fa04cc1358537012e11b41aa83610a3e0ae49c384ed2a02433c4ce40858b5e03bc0a18145010a08ac9c340858286192c331853905c20214135407b80f6001c49580030b5e03bc21e811d010a0f9c1f2810b13390216050816e80f7001c495800300ea16bc07781050a42148c03d834f24d901ee0018521000e24ac03a85af01de041403d866309d901ee003892b000601d429185210b5e03bc082807b0aba49b203dc57504be0b8203ac5af01de041434c84a5021a2bb421e8137079619442ba40638cca0a1a01fd50326f61812003c99d000e14d401f8c95022e0444938806300ea3acc0558ce880c7001c9388535007e325408b8111010a3aca01fc9cf000f2afc003803f0007000c4ce403f800e00bc1bc803f021248bc1d78cd50e5100fe9e88391071e2a2458889ea800f267455f8109022e12ac2f0803f0d322b6408b8ad300c6119426684fd157e04242558969035200fc34983790d324f441d987290f3a07742d7813918ce54842e986290a7212cc0038cf50195018e08b8abf021212ac4b481a9007e1a4c1bc869927a20ecc394879d0b5e2b6463385d302720e84031832305362c64231853b0bfd018e01f8699022e2afc08484ab12d206a4349837927a20ecc394879d00be04e439686ed032a162c125817f00f500fe55f81af0372045c01f856b1982042404680630e521e7409c403f835e25a4068811703722c440b98087058a042404685af049e065421990a921b23894142827f1f1a41c42a285710b321d9c3b2874f022600fc5c090b704ae43120b9c323133903460dc8b110b5e045c23186030ba606bc084808d06f203446338af880c70de40b98063076506e60d785e1157d06be56984db066e189411640cb862a032a003c0070a0a22ca003c465000e2d648f4860709d106a60d1808c833b370c0d7863a831b01fc31d81ab07f505c62118419224104ae0958e6481630efc058416f809a05120a9c8a7260d03ce01a81c2819f033c03a845b1331033e03a845b01e6259406780870d5600540f680ef08aa0e148d3939705ee4d3c1e080bf02a60444196838d01ea369409781b9015e1ffc0c1833b06e2533456b40f981f2243a0b0c3932b0d033e067807481e753e403ad4fb01de0054231892b03da11541bd8969010e03cc03a8361053632545838a8905d614a2079ca6301de24ac4b48087002a0dec22a899d070a336417882e714622a241cd926280eb50b44ce401580ea20fc56980ef08c600540b086a129ae0d64079416180ea20fc077892b04c200560778075107e0584495867d157e005413d4161907e1a840acc33d133903ce90085be80eb07b40778075022203cc25282670982017a079c075019f03bc22d892480eb03bc03a899d019e12040ec40cf81de118c06785cf0d4226741c2869d03de0d44a2385fd0ba611543b18a88819f2674077816100eb267406783a901de24ac084807502b203cc0b7415981de07b46a940cf81de24ac0848455133a219c54880cf02b225b20b7c95b002a2a420b0c92b10ce25020acc08710a503be23080ee82af376c3328de282ab022c6ea8de504d2376209cc4330c2d04d61bd949113e5008e5448ad90866008a093c19b1a3e049679b81159e7a100479a4107a562157a077c45f159d02ee05d83ad063d02ee09380bb1042100c6ec40d98ca6089a069c6990b5e1a8c3018035069e15b2066c29f0b721212063c3ed0177426c41890c48107029404140b7a982079a048c3e9007315b4257401da76a03f434c8aed259e0c1c07785d909fe077c33981592985000e001801d00720126048838280730074001853500920cbc01c916d02e206a2018cdff1f1a37c41298e110cca00c470c407b80f6198c32580b680f7426c03d8f50816f115c1cb407b8922125484f8649214d00e6001801d009200e429a834a8073000c8b6836d0a6a0074495802f00923ec47c680390bae0b4a024c535031a045200ec067000714d40018acf003a13e405d815703ca0edc06980c702c20ab2001c0490ad2000a024c00327c605740b7804900064f8c0ae838903d2259429a84b501b202dc0df8315019a01ec9c880f12a82041c7d88dd9035608ea083c02f04ea376c7d0825b11f101ee0df84b50a6a073403c807b005e09d475a8fa1058e23d412d8dda80f712d46ec808700f502de06c84b500064f8c0b7838903d2259429a81dd026a0ac407484b11f6230cc6ec80b7036e126a06cc003024a12d41c481e901b20ac401984b081b34f8c18c8313063a05bc0ae8c1f071207a427c80cd089245c4241832903ba00cc2fa85c7089e0ccc29683f2809307ac13583f124fe0552001c965000601240438117096a14d40178dd880e717cc14c40498a6a000c017810712c9000e03989650a6a000c02480d9020f00e40d440d981b24a240828535027201fc1a581071f610126001807312ca24ac27c84b5033a037c026804905620744352850d07ea199422741d19f6237640d88f02833b24ac001807312ca14d41a5807b02ca0ac4933819d03fe0b2493983b680f714d4253859f1f61000e4b2807b0006022c47c413591d2499c416400380e603640b88003026a07fa001c07301b201ec03f80d302e2031c00181352721000e1db800303ea05520b8c10502e101ee039896500f60364082813902e3170c171413981b2)))) (q (q (ReplayFast.packedGroup 6 0x19433e8699094a0074197827b00c60de42fd803116b208a49f886bb29720382018c37900063e342ea86af0069007603284a5000e24ac0778ad30096002402b8025051a079c26d8b150b6a007403d803080cb015c00940638096015c0128009000e24ac0778a9114d22aa42a6820716b254d49f894b91dd60b82025c00900ae00940018a39137a018c23f804a80c7002402b8a39000e0dfc012828d125603bc5698699094a291c4ce806509b62c540b381e500c610f406380e704120362032c0570012000c197860a80af536c012800712562a240248009154a26741ca869f0a9a298a024c009146100d653c854d15690096003892b01de00d42138024806b001c49580ef00120334012c0130d4e0562004c09f075216bc003892b009203bc00180090d32129402b8603006a019401283cb00fe1a14343839f024d01fe003892b0092027c1d480090d3203bc2d7803500ae019401283cb0132025c0468ad302da000c2528d1f0c0619f413d86a30cce12fc9b483c700fe06ec37586ef01050196003892b01de0264024809f075200242d78699006a2b4c02b816d0146129430186a30ce618cc333928328024da41ab835f06ce4a9427180a50512146c1e3809b01420a1403240a5800e24ac815899d01b6557441540a38d3216bc06986330cd1025e34c80570b5e1a8c1a080970546034a04fd271157d0266003892b01de4e1c3538699002502161f68f748107000c0af89ea80c7001c49581d50106074a02bc5a50bb9004e21980071256004c024805700263b2c91740578146001c49580ef157e0de4009805700c6020c1d9872902861bbc0c540638146008c003892b01de2afc1bc805707661ca43778c6301e2050c27284ce8047008c051404b941e286c0628a488093029402584d50091012e07780a50b5e26e4042952c809303bc2d7823880272afc004c433002600244ce804b009228c2025c00712560bbc1748a63109a2a22024cacf000e267456c8013125603bc1bc8049011a04f46334013933a10cc0258009159e1714531801305ca2a22009c00905de28c456c800712560de400180bd009202344f581f11036347c5698241047e004a025c5cf159d0026003892b01de10cc00480071256012c1bc837d06fe2aa421d899c80972afc56c804b000625a44f580570006008c1da82a10e521bbc3ce80990fbe318c341909d089606ac85c935f1c2d012e02b832d00c6027c34986610cae198c55f8ad906f20ec4394879d000e24ac1ef86831512174c16d80ff02062674055804b15a502ae0018d1f03360a9a04fc433065a2afc865800900ae000c1bc83b1013e1ca44ff879d03261a0a031c00904fe0a0419680630cc6053a051c00313d5018e03184332195018e00180a313e622fc03190d881472afc04fc3790866152404c872880c710847124009957e28c403187492416015c0018379013e10cc1d887290f3a02ac05190cb0cc6192c00484b90b3502ae00190c50cc6192c00484b91a3e3d52051c4450d062b6204fc233213a0644222844721464164768409984e22b62031d20b1f620d2c003892b1f6e30c4031921b1f76026404f8663083a3ee204fc003000e24ac3018605056a0adc1d382d50281026604c809e80c7168c2cb8062813f181401394ad2435026633086630c96486c0008b6106320b0a04bc341109102160a784db018101ee003892b0132029404180ef00f61e040e5932125660f6c91782be80f73e343c0939f00f60214208909f04a641a2042c20f213901ee84c825320c900c609f91e300620e0420f918480af000c09a401da992025a001c07b067e015c0518003003a197c33285af0109015e051809f00ad028e05184db0005027e19f807a80af028c001807b060a001c49580ef0c4a03440558649000203cc12780571ffe3fe42a0935880af03cc00e80a300060344055866300f61894003892b01de041402b8ad9013e46bc08e8feb08fa10242d8409f80f635e404f405780060344055866300f6028c3128007125603bc0828421080e015c07980d100f635e40654057a35e04746ef847d00ad03ce00180d10156198c003892b01de04149058a311f623f2c7e7825d080e3e848d78fc88157028c003892b01de0414302901501563f14801842108260a346f68fe50b9e125a068c01d086502ae003892b01de180c03d86250006133400e81050682127c33440a3800601ec003892b133a07ac8c184de810b482c2198fd480eb011c0b7400380ea01ec003892b01de04140428003044202ac8d7846b013609348df85210672028a055c003010a001c495807b22e60074077828f0446086c07986930155032e00e80ab95b2027e55f80071256041454482fb14c5025e8d78c7708d50216003892b00f645cc2d780852416027c003892b00f645cc08294c92416168c00e80970156191c2f68ad301de210416c861f0a62082a055cfaf1f8a096414681691489025e34985df02d20b62042c097010a3f3204bc007125603bc7e54085880a107c10b8dda803b001c495807b003a307c4ce407b8006001c49585af01de01d403d8143028a0a540c7829680f701d4003892b00f6040400192710b5e03bc05280a1011a3f3c7e5841d0826101c7e68fc71f921334a8a940280eb001c495807b00ea06144ce4075800e24ac001807b010a028414284fd00ea) (q (ReplayFast.packedGroup 6 0x3ca477a8051004a0caa005c421189a04d40998073026e123403c84a10946515480b8f7d1f264f5c95d80590a8a09bc842801f0e0e1c2c8ef86e7043235d40c383051e4e051c0054137806a02668e9813707e501ce03580730132474c09bc521087d04d64b28073049104ce03d842b021203cc24c91d307e60064a4c412b886236e2094c1291c96102c7344129881a108c8a04127839e07e420a8409220d046620784071b71045e8a184211c990216228808482271a544b1410d8c12114a085c10b03021ae2085c20502fa1c3411e410980f611cc0794105a5760fdc1484103a48603ca07ec0fd1e1d040675c84011d7d03fe0db840d036606b421190ef1e422dd47bb40fd9e12100478340eb80fa119407940e181d6038420d84231fb503ee095817122ba106c88e40d387da034a079c2a509e6013c00ec35d003903c679c8f37032e3cd2076c3d312c9039e6e58dc70826373a070c0e101d5038e1e680ac81c3401420c8fdc81bf0bd4211840f1fd10376145892481b701f428240d9a71a076a06aceb71d7a105c75f40d39fda3fd4068c6791fe1033620083ff22b9032e20591208193004c02d40c780fa47da001c161000501de03b8002818b072400140c388ba000a060c5c90005023e0478002817b03ec00140b989ce000a01bc037000502de13b8002816b058c00140ab908e000a053c23700050296133800280cf019c00140338066000a051c83f000502862ac8002813f20b4001409b96a2000a04cd5ad0005025ea6680028123534c001408da722000a041d297000501fe0ff800280fb13d4001407b8a02000a03cc4cb000501ce26c800280d7134c001406589a2000a031c4f90005017622d800280b7144400140578a1e000a027c50d0005012e283800280931374001403f800613d43e5864709ed00e62c192bb06560b6a01ac4d7000500a63548002804f53dc00140258a420f9a00ec003003a135c22d89ac803b000c1b781e9076e00748c18c1f02ba1344181845b0aaa1184013802502ca50cc8e9844e804f460c0578c3b161e106c6254025868204a423b40238046000a00ec00309ae000c1db850701de18dc1b884d123a6000c0f4830306ca0edc28380ef0c6e0dc498383c1003a113a011c45b12c9007633b836b09d6199401480310071001600180050d261fba004c38b076e530400480b506220d2ca6080b500120c4401894c100120e2c05a801d2602009c012829b006a008c9a192e70b0a113a01cccef163e100c6754035800606fc01394c1016a007493c800900be00949a191c1040100768b694c1016a259400194c1016a12241b88311001200941a5806f00f2135c00e402787160edc0018025298202d4013800d00fa01e41b8821309961092013c57d0012009400c846d02964b9c00184f50b1e164425e40098716002401380030d4a16bc09d863500b602e2013c0030012009411f821d298202d41c581bf004e0edc00184f5237a00fa013c00309a200261dc8003004a00d40df94c1016a066c1918965048208fc10e838b05360c5401c8027003a0a0428d8008804f000c41f8241014e0a0c0134039847e0a6c024846f060200e49838150809309040648c1104fa016c00180c30172141c2ff403988de0c0430993fb0caa0b448c985af0cba50e201ac003064620fc120823f043a530405a838b0536077431e86b70d4a16bc29986750c224d0c1b982d12326190c2e080a9078a14040f4806102e90096001803322da000c0df94c1016a066c02f8039006a00944b280490006530405a8965037e066c188805f006a00940c1856f13b20cc431d4049831a11446e64039a98202d4188834b006a009401c403f842612da01cc38b053645b428d8003006616bc2c583fc806b000c0128311298202d41c581bf006a141c8b681e9076e037c26b927302f600e41a586510cba199410f829128020adc05c40398006134402f896500725064018403980720d4c7994039810e376a01ac0030536122401184d7298202d41b884d1004a0e2c2c583c70c9a19642d78581009e500402e40238006135c1c5802300a2038c2454025a98202d4057821d004a530405a838b01520edc0018019043a530405a8230806301cc263402580060e2ca60829b037e07a466682d70746000c0df94c1071607a466682db006200d46088285004900d6001889f0bd21442012c031071607a406f94c1016a0094054806b0b5e156c0134031a98202d4057402780061a943c4402580060094a6080b509ea1224021821307d5009600194c1016a0e2c0df882725c5008e00184d7058100760c6819c80271a940014009a3660ff2003c2b31bc63fa42018fda8007001c49580ef001200940018013003a008c0a280d501ba259402480272b024e740458dd91bae37746f082590822055a013c0490026009c003892b01de004c0a28023004a00249d49059078e4bd42ff40238026001c49580ef028500760018007016e24aa009c01d0006015c0048007125603bc0098ad30d320fa42d080ed0046186c941835706be0d9c08c868b007e09143ea83cf0cd1008e34c85a1012100760018057000e24ac077801315a61a641f485a101da187c01c400380ae0094011801d0012015c012828d000619f456984a5059e482c13d837f157e18544f5401d8012015c012828d000e24ac07780030096) (ReplayFast.packedGroup 6 0x1a608c8065009200d4045801f00fe01a402e8965046a06d2034c01d00f60f341f383e30a4a10ac034407f811601ec0778065009200d403f812b2a0901fe024808b01de01ec0908119003e00d418181e5041a006ca2a926f00ca02dc03f808d001e0034499810e811b022c0258065009200d41f3875f07c619a421586b70c624b3c289948080ff45e4046807f013e0d7c1fc8933044a23a401884ba8243011c22640b7806a515414b408b809201940458063024202dc095c93303f607f41d089b0816f00d405b808a8243022c01a80670579022e009803501161454026c04d00a20792045c01b006a51549378049011617ac98883db0b5e00c4155408b80260484024926f003604ac0238051011e022c13d8695127904ae00980350a2904860328049079a00d4a8280c2823300d4a2a8065009246ac0ef819b06b60da41908bf7179630a41218c34822f049c05883dd0ae619fc34b862f0f5104361f680871bbd042e6dd8dbd081636da063cdcd1b8e105c6e740bd81ea0a7205cc3c3125100a625f802900b602f405c80cf08a20a74075805e8117031c0458871034a06c42048f648117031c0458871034e373c2038dc8818f04ac0638f2108123c92012c0251bc1039e30683070cd1031e095811908423c72061c065016600d40248933033602de03383e281670fd408e40a181ce10a420d84211edd02660e38421085902560ee81e5091213cc026834c812337942038dde811f024408b808f081239aa048d1532266103c72d408f880e045a045ce2b1c52101c717402d805a0842041c0ef1f6e3ed40cb8fb2810311040cb84151bbd00b60168197082643ba039cfc7032e3f22035c325064e0e1c5ae403f81de0622016d0e7080e4382013d3710c05009678581b11f95002e013800b004a0eec01f91ff2a0a0134a8c802d00d6015a016c02d004a002c039912b081a4532039c02d0016107c1ec406b8cbe009a01fc025005a00fc204840d006a453201fc02d00160094895841f006a0f62016c00b004a009c7238e53080a0f64016865f1ce100b60058e47004a394c20283d9004e0eec016804d006a5412016c693005a0094a8c8056805b002c01283bb004e391c729840507b200d48ff4027804a002c0138e471ca6101c7334027804e1084204913c804f4544207912a804b002c01280270059007e00e807b289a014423e843508561d140798525003e05340358470805b3fb4207900c804f002c013830b0092009c005830b00960c5c012805d12ca021c04580ef005a19942d78a9511f500b6332926e804f00b42ab8035004d00b68038025081a002c7f6402780ba0f82012c0ef0016391c012830b06ee397c01386610cb6193c7388e6f202e00b43048579091e5154a828df900a2153c6df830f0c321dfc2f792df0c5a39b2016d0170142123c02f4027804a002c185837700ba035c0cf402581de002c7238065055d007e028814d22fe54ca005cc4d00160f5400f830d004a01ec0258027166e0174032809106e9009e20d900c804b007c00583a50779007e0059583003e01940128e530832453200fc5f9003d00961ea82ff0c41007eac1807d009e0194ac1400b812a002c01f80252576023c0419091003e096c86b401fa5764244626802700e60fd45b68f87202e007c383870b23be1b9c040848d00fa126403c8d7525e651547968ea520ba48dc016853d0a4208648e8830506e102060138b6d202e4aec84883f51f0e007c38686cf189a04cc8a880990d8611f477e8f2d02422162013d2bb212231340139159083e45442158081202e02cca5a805f09263e1a059c57b189a123403e84f309523e1c00f870b0dce1c946ba81f71e5a4e348b44083811e0254005803f189a560c8ee800d2a0a030c2158082811f0254005911f011e560a04ac00b007e31347ef805984f201f40598037001e00348e881790a420f848fb80b6807f35dc68c855702ed00960058e391cce155c2c18025048e0f92012c557166e3134ac191dd001a0f9c03c80c3085600fa005cc4d0b26002c71c8b370036009c72f841d1ca60094737938d1b7e031c21580812576405c7068059091a01f42e684f3012a12a43588dd0818f158416583e5001e003413c8179018d009600d8e5f083a394c59b8c4d004a405c25680810b1a539c05991d1001a00da040c42b090d009600d8e5f083a394c0138b370b263134304802508564aec7068059091a01f42e684f3012a12a40868dd080b3017ca5a84931ba1009659b8593189a478c6fc92bb012a00ec6df827900fa02ca00dc065026d002e2108fdf0016006c0128279189a04cc04c847d1e4e06941fa8f7c804b002c2108c4d094600940998ffa804b513423a401b9fbe108c00580870102006c210914d004a01f46b48c4d2576422c02c866d016710e4903405980fa12342118421229a35a40458c4d085613cc97884a9202e3e0c22981a50c123ca49c69160804b4d0c8458571296a09e436193691f0610d477a915f1d420b34059810a8017108421185930016453401293430c4e4d0c84594b529ce09e43618f83202e10d477a801f07323a82012c4230842002c8a68d69189a01f42e6905504de009423284f308560bf41f2800f001a05e2012c26d2576422c1818ea100fa12346b48c4d085613cc97884a9202e3e0c00f870b0e1a1b9c3678d750ac6))) (q (ReplayFast.packedGroup 6 0x4c400189650222007c4f680218002129405a850b00bd007e36d872f27610056001805d12ca006c0438455019e00540eb801f0042149c66c4021800a0e2c00d8015003e140c06781d7000601744b2808708aa312437a86db004204b200fc01b003e0012010c0bf03d1007e00a80cf03ae000c02e8965010e115407a8c4919b204bc37780bf0e52007c17682f3077207a41c482731495007e00a80cf03ae000c02e8965010e115407a812f017e33641dc83ef1519003e00085af023d0016002800f003e03bc07c401f801e03bc475400f81de000c02e8965000a003c04380011bc613c4740811b1f71003e22880b9017a004c04b400581de0444001805d12ca001400d8087172e2e546d2805904a24e2c03886e9001e03540bc9450800b001400f80ef0222000c02e8965004224a422880011d79008675c80171b4a06f420686b523fd005e11a807901b5001601080bf003e000c02e896501de11540438005015e011c1f282f912e2005c067801503ae3362010c01f01de0444010800300ba259407780231cee215c18195d92ad2148c030810901d60aec494802588a236ba011c05d000603bc2788e76804303bc088800300ba25940438e7709e2369200fc01b01de0444002801f02023ada00bc05d01de005c492401f800600b200bc05d12e2264c06783ee800b000c02e8965010e03bc0888da48007000400194fb0b5e005c0178005003703bc02e8924802f00cc00280032b0601747da849d1f71000e01980130036000c337867129ce03641fe4003803600cc00280ef00be004c029834706860d2400183fd01f64d0c8e994e7014a0fcca5a800d0a4208bc00b88ed0042124c0918089003d008647680c70846095200fc9210d2a24b2001c01b00660014077805f0026017413c8021003e000c1f1401f8cce478c1a48343001a01448e083ed003e009401184232272412c78f907d0a8214bc1b140239bea042c0118e48804b3c84826913f00470c3c510401f84c6007a010c27923c603bc0d18645271a1584165878f07ca026c01594770342015418488b70042103c20586be8043080c18480211c863c7c74d8f7504de0522010c1290846124c6e4401b81ca004c002805d0ce2006c023950e803700cc9c5857480330334065911c802f289c34a8986802301744b8400b8002016a002c0c90003019400b8001000a1994331800b002201c4013400b800a19940058017800200143318665006a006400b801b012210242108fea803f22746fa401780020014332801b006a198c00c8049002e09ec0478065013a044a00bc035000a19943318001002e00662c48604802f000400286630cca181400080050cca030c01a9515001a53bc000806500ea3ce4033805f23a601fa008c1c7013210da005c11d00030194024803500f60074000938b00ba474c006837503c607740f080ed114e0082000c0ef000a199402480010016113c8d5801e801700140248035015e0d040084001800a194400080ef0cba19940328049006a002c00b80af049e0a1402f805d046a056c07e86090032125408a401980763e4200bc00b000a194400080ef0cca0194024805f0126008c1a2840f0791002e07780050cca019402480350016113c03d893303360f9c1f181df0a4a10ac081400b80ca00f2002c00500ba002a008c371260d002e002800b0cbe0194ac1864d0cb201a4937804900ae138496185af0756346c01880731f95002e0348011078e0fd4050800b00ca01a400883c726860a540248069002210bc03283c72686005c0e3929f0516235a00bc06500d200441e39343009200d401f90250166253400580a0802301a4032938b0239002e21781ab086e3782002c00b00ca4e2c00c807b000a005c008800b00922594032803506ea30d40d58b0c8033004c053801700220194024857712c9001600e8004802f0fd4005401180ca0044ac1800a8023002c0348065006a0044050807b003a2fdc1ba4011801601949c5400b8016009403480f10092259403280430022266c01a80188023012c020801700922594008865f00d2019441085af066a43a2025c041002e002c024896500ca012c2d7833501063f22025c04912ca00d40c189e70023005c9378069009225940058011011614aa008c0170092010c3268659004a49bc01a85af002202ac4c7800106be125403580311f91010e00b865f001601244b28065006a029c00c807700bd01069378035157500660c189e6802f002c034811c80170094024896500d2002c2278293002e03f40d38124802f03bc02480af006a4c1c0a98043002e006403783710102178a005c0ef00ca017c025804900d219642fa85af015e002c18f83ed01a100960348065004a03bc025805f0082113c32c85f501a502066bc80e88083012c077806500924854057800f079a077c02080810b7616dc8c94081803a01ec0258065006a039c0794041809200b60778564804b01240348025005a119c057402d804a019428e802500d200d4040802d008207944d64083832e3f2a040c02500d249bc01a811d0106197c02082df03ca0232020c0410b5e4ab2012c04912ca01a404f8145028607340408024813f027c03483c70c9a049c32c81c50c12197c29585e70176037408b409f80d20f1c32f80b10cb2071433c800a811b0eb44d0408b8b5e116203fc10d06a5) (q (ReplayFast.packedGroup 4 0x34001805d23c625941eb8291020a000406f900501fe3792006c005000603bc2ce80af000216bc006801709ca003c0198005000603bc2ce84e5002a0b1402e896500be11440c1801901521ffc02283cd1cf63d243fd8f80803301b40424017800603bc05780130002028c02e8909046a011c00b83e52326149435b81f2802b000c02e896501de085402380170152017c03684510f49003600180ef015e16bc00080050b3a1394051805d12ca00440068215008e005c1f280a900be01b422886b70885003600180ef015e16bc0098001000a167427280a300ba003400a89c913861a547fa83ed0032005c02f401581de0174492805d05e627ba006c003015e0a6c004838b0682086c23b8b2d020d0016001805d12ca03bc0888005002a007c011802511ce23941c5801b020e003403880130b5e003c484851b07ca17f42de85210042179200dc0ef003e005401288e50046000c02e89650036021c00281dd02222c1400085af1b5e36c420584171b5601646d440258046000c02e89650036021c077811100020304938805f015e009200fc01b01de0444001805d12ca007c0138029000249c4057831a804f007c001805d12ca006c04380ef022207046d3401f802a01744f7801f0047005407b801a803f006c001805d12ca005404380ef08aa) (ReplayFast.packedGroup 3 0x130016000400180630026013a001c003019e00144e7801080070004001800d000a00242f78039000d002600080e08007003c0ee800d000a017400180ef009a0e7423483e50012148c00a801908f2005c03e80eb0036480c0f4401b86ba0d54077805d02d6077406284f308f60b7200bc00d001e03bc001805d12ca0054026939d002d0066026803703ca0664056401580ba0e74077801d00f651342398094801f000c02e91e3001a2594007801502aa25fa00bc05f04f2114406f9004802b017400185f923fe035c9ce8035012e038a007c5af000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37660 : (runProg 6 (evenMask 217) (s37660,get4 s37660 0) p37660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h39 h46 h62 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4163 u14 14) u42 42),(R (R Z7466 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z776,Z5313,Z776,Z776⟩,⟨Z1821,Z6244,Z1821,Z1821⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6807,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z150,(R Z4450 u48 48),Z7604,Z150⟩,⟨Z1024,(R Z5516 u48 48),Z1024,Z1024⟩,⟨Z2182,Z6388,Z2182,Z2182⟩,⟨(R (R Z3234 u47 47) u61 61),(R (R Z6939 u16 16) u80 80),(R (R Z3234 u47 47) u61 61),(R (R Z3234 u47 47) u61 61)⟩⟩,⟨⟨Z331,(R Z4794 u48 48),Z7735,Z331⟩,⟨(R u93 Z1299 93),Z5956,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2466,Z6524,Z2466,Z2466⟩,⟨Z3495,Z7180,Z3495,Z3495⟩⟩,⟨⟨Z513,(R (R Z5081 u14 14) u42 42),Z513,Z513⟩,⟨(R u93 Z1527 93),Z6086,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2603 113),Z6666,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3843,Z7377,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4234 u48 48),(R (R Z7487 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z923,(R Z5343 u38 38),Z923,Z923⟩,⟨Z1837,Z6280,Z1837,Z1837⟩,⟨(R u124 Z2986 124),(R Z6826 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z179,(R Z4527 u42 42),(R Z7637 u88 88),Z179⟩,⟨(R u93 Z1082 93),(R (R (R Z5588 u27 27) u91 91) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2223,Z6422,Z2223,Z2223⟩,⟨(R u120 Z3299 120),Z7017,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z360,(R (R Z4838 u27 27) u91 91),Z7758,Z360⟩,⟨Z1354,Z5990,Z1354,Z1354⟩,⟨(R u113 Z2506 113),Z6560,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3582,Z7259,Z3582,Z3582⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z5141 u14 14) u42 42),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1593 93),(R Z6122 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6722,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3882,(R (R Z7412 u16 16) u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4276 u100 100),Z7516,(R u65 Z62 65)⟩,⟨Z969,(R (R Z5377 u48 48) u100 100),Z969,Z969⟩,⟨(R Z1975 u110 110),(R (R Z6318 u16 16) u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u124 Z3080 124),Z6848,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4604 u38 38) u48 48),(R Z7657 u88 88),(R Z268 u14 14)⟩,⟨Z1146,(R (R Z5662 u27 27) u91 91),Z1146,Z1146⟩,⟨Z2251,(R Z6454 u88 88),Z2251,Z2251⟩,⟨Z3335,(R (R Z7078 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4916 u14 14) u48 48),Z7785,(R (R Z403 u80 80) u88 88)⟩,⟨(R u124 Z1454 124),Z6022,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 Z2524 49),Z6592,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3644,(R (R Z7305 u16 16) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z595,Z5209,Z595,Z595⟩,⟨(R (R Z1656 u80 80) u88 88),Z6154,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2734,Z6763,Z2734,Z2734⟩,⟨(R Z4011 u100 100),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z4011 u100 100),(R Z4011 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4328,Z7565,(R u1 Z100 1)⟩,⟨Z998,(R (R Z5448 u27 27) u91 91),Z998,Z998⟩,⟨(R u120 Z2076 120),Z6352,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z3096 124),Z6866,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z291,(R Z4741 u100 100),Z7688,Z291⟩,⟨Z1200,(R Z5719 u38 38),Z1200,Z1200⟩,⟨(R u109 Z2318 109),(R Z6486 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,Z7136,Z3417,Z3417⟩⟩,⟨⟨Z495,(R Z4986 u48 48),Z7824,Z495⟩,⟨(R u93 Z1490 93),(R Z6054 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2556 113),Z6624,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3767,(R Z7341 u88 88),Z3767,Z3767⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5247 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1759 u100 100),Z6200,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u120 Z2822 120),(R (R Z6785 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨(R Z4084 u100 100),(R (R Z7450 u16 16) u80 80),(R Z4084 u100 100),(R Z4084 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4190,(R (R Z7472 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5317 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,Z6254,Z1825,Z1825⟩,⟨(R u49 Z2895 49),Z6811,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z160,(R (R (R Z4486 u27 27) u42 42) u91 91),Z7612,Z160⟩,⟨Z1031,(R (R (R Z5527 u27 27) u48 48) u91 91),Z1031,Z1031⟩,⟨(R Z2187 u110 110),Z6396,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3258,Z6951,Z3258,Z3258⟩⟩,⟨⟨Z343,(R Z4804 u38 38),Z7740,Z343⟩,⟨Z1321,Z5964,Z1321,Z1321⟩,⟨(R Z2482 u110 110),Z6536,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3501,(R (R Z7193 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z539,(R Z5089 u14 14),Z539,Z539⟩,⟨(R u93 Z1532 93),Z6094,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2613 113),Z6676,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3850,Z7386,Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4254,Z7492,(R u65 Z34 65)⟩,⟨Z930,(R (R (R Z5353 u27 27) u91 91) u100 100),Z930,Z930⟩,⟨(R Z1920 u103 103),(R (R Z6294 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2999,Z6830,Z2999,Z2999⟩⟩,⟨⟨(R Z189 u100 100),(R Z4536 u48 48),(R Z7642 u88 88),(R Z189 u100 100)⟩,⟨Z1107,(R Z5603 u48 48),Z1107,Z1107⟩,⟨Z2230,Z6430,Z2230,Z2230⟩,⟨(R u124 Z3309 124),Z7059,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z369,(R (R Z4843 u27 27) u91 91),Z7770,Z369⟩,⟨Z1358,Z5998,Z1358,Z1358⟩,⟨(R u113 Z2510 113),Z6568,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,Z7273,Z3614,Z3614⟩⟩,⟨⟨Z569,(R (R (R Z5150 u14 14) u42 42) u100 100),Z569,Z569⟩,⟨Z1606,Z6130,Z1606,Z1606⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6738,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨Z3887,(R (R Z7419 u16 16) u80 80),Z3887,Z3887⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4292,Z7530,(R u65 Z66 65)⟩,⟨Z985,(R Z5411 u48 48),Z985,Z985⟩,⟨(R u39 Z1987 39),(R (R Z6326 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3084 124),Z6853,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z276,(R Z4652 u42 42),(R Z7665 u88 88),Z276⟩,⟨Z1155,(R (R (R (R Z5667 u27 27) u48 48) u91 91) u100 100),Z1155,Z1155⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),(R Z6462 u88 88),(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,⟨Z3352,Z7088,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z408 1),Z4941,Z7795,(R u1 Z408 1)⟩,⟨(R u124 Z1459 124),Z6030,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u49 Z2528 49),Z6600,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3684,Z7313,Z3684,Z3684⟩⟩,⟨⟨Z605,Z5221,Z605,Z605⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6172,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2770,Z6770,Z2770,Z2770⟩,⟨(R Z4016 u38 38),(R (R Z7435 u16 16) u80 80),(R Z4016 u38 38),(R Z4016 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4374 u27 27) u91 91),(R Z7571 u88 88),(R u1 Z104 1)⟩,⟨Z1002,(R Z5459 u48 48),Z1002,Z1002⟩,⟨(R u109 Z2116 109),Z6360,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3100 124),Z6872,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z296,Z4770,Z7696,Z296⟩,⟨Z1206,(R (R (R Z5754 u38 38) u42 42) u100 100),Z1206,Z1206⟩,⟨(R u109 Z2322 109),Z6494,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3430,Z7143,Z3430,Z3430⟩⟩,⟨⟨Z499,(R (R (R Z4997 u27 27) u48 48) u91 91),Z7834,Z499⟩,⟨(R u93 Z1494 93),Z6062,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2575,Z6636,Z2575,Z2575⟩,⟨Z3795,Z7346,Z3795,Z3795⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z5252 u27 27) u91 91),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1763,Z6210,Z1763,Z1763⟩,⟨(R u120 Z2868 120),(R (R Z6790 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨(R Z4094 u42 42),(R (R Z7454 u16 16) u80 80),(R Z4094 u42 42),(R Z4094 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4207 u27 27) u91 91),(R (R Z7476 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z894,(R (R Z5328 u27 27) u91 91),Z894,Z894⟩,⟨Z1829,Z6262,Z1829,Z1829⟩,⟨(R u113 Z2934 113),(R Z6818 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z164,(R (R (R Z4495 u27 27) u48 48) u91 91),Z7618,Z164⟩,⟨(R Z1038 u88 88),(R Z5537 u48 48),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2198,Z6406,Z2198,Z2198⟩,⟨Z3263,(R Z6975 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z350 u103 103),Z4815,Z7744,(R Z350 u103 103)⟩,⟨Z1335,Z5974,Z1335,Z1335⟩,⟨(R (R Z2487 u80 80) u110 110),Z6544,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,⟨Z3528,(R (R Z7197 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z547,(R (R Z5105 u14 14) u100 100),Z547,Z547⟩,⟨(R u29 Z1556 29),Z6106,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2617 113),Z6692,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3857,(R (R Z7402 u16 16) u80 80),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4260,Z7498,(R u1 Z38 1)⟩,⟨Z934,(R (R (R Z5358 u27 27) u48 48) u91 91),Z934,Z934⟩,⟨Z1957,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1957,Z1957⟩,⟨(R (R Z3023 u27 27) u60 60),Z6839,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R Z193 u100 100),(R (R Z4562 u42 42) u100 100),(R Z7646 u88 88),(R Z193 u100 100)⟩,⟨Z1116,(R (R Z5612 u48 48) u100 100),Z1116,Z1116⟩,⟨Z2235,Z6438,Z2235,Z2235⟩,⟨Z3319,(R (R Z7069 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4859 u38 38) u100 100),Z7774,(R Z378 u16 16)⟩,⟨Z1425,Z6006,Z1425,Z1425⟩,⟨(R u113 Z2514 113),Z6576,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3619,Z3619⟩⟩,⟨⟨Z579,(R (R Z5186 u14 14) u48 48),Z579,Z579⟩,⟨Z1628,Z6138,Z1628,Z1628⟩,⟨Z2681,Z6742,Z2681,Z2681⟩,⟨Z3982,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4310,Z7538,(R u65 Z70 65)⟩,⟨Z990,(R Z5422 u38 38),Z990,Z990⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z6334 u16 16) u80 80),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u124 Z3088 124),Z6857,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z283,Z4692,(R Z7669 u88 88),Z283⟩,⟨Z1192,(R (R (R Z5679 u27 27) u38 38) u91 91),Z1192,Z1192⟩,⟨(R u124 Z2274 124),(R Z6470 u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3359,(R Z7107 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z455,(R Z4947 u48 48),Z7803,Z455⟩,⟨(R u29 Z1477 29),Z6038,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2532 49),Z6608,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3721,(R Z7332 u88 88),Z3721,Z3721⟩⟩,⟨⟨(R Z612 u80 80),(R Z5228 u42 42),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6180,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2785 u126 126),Z6774,(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z4046,(R (R Z7439 u16 16) u80 80),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4384 u100 100),(R Z7577 u88 88),(R u65 Z118 65)⟩,⟨Z1006,(R (R Z5474 u38 38) u42 42),Z1006,Z1006⟩,⟨Z2133,Z6368,Z2133,Z2133⟩,⟨(R u124 Z3104 124),Z6877,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z300,(R Z4777 u42 42),Z7703,Z300⟩,⟨Z1213,(R (R Z5796 u38 38) u42 42),Z1213,Z1213⟩,⟨(R u109 Z2326 109),Z6502,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,Z7151,Z3462,Z3462⟩⟩,⟨⟨Z503,(R (R Z5064 u14 14) u38 38),Z503,Z503⟩,⟨(R u93 Z1498 93),Z6070,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2579 49),Z6648,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3811,Z7356,Z3811,Z3811⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5262,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1811,Z6220,Z1811,Z1811⟩,⟨(R u120 Z2874 120),(R Z6794 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩,⟨(R Z4134 u14 14),(R (R Z7458 u16 16) u80 80),(R Z4134 u14 14),(R Z4134 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4219 u38 38),(R (R Z7482 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z907,Z5334,Z907,Z907⟩,⟨Z1833,Z6270,Z1833,Z1833⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z6822 u88 88),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z172,(R Z4518 u38 38),(R Z7633 u88 88),Z172⟩,⟨(R u29 Z1044 29),(R Z5571 u42 42),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2217,Z6414,Z2217,Z2217⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6994,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z354,Z4820,Z7748,Z354⟩,⟨Z1347,(R Z5982 u88 88),Z1347,Z1347⟩,⟨(R u49 Z2496 49),Z6552,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3546,(R Z7237 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z560,(R (R (R (R Z5129 u14 14) u27 27) u38 38) u91 91),Z560,Z560⟩,⟨(R u29 Z1569 29),Z6114,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6704,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3874,(R (R Z7408 u16 16) u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4267 u27 27) u91 91),(R Z7505 u88 88),(R u1 Z42 1)⟩,⟨Z959,(R Z5368 u48 48),Z959,Z959⟩,⟨Z1969,(R (R Z6310 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u124 Z3031 124),Z6843,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4594 u38 38) u42 42),(R Z7652 u88 88),(R u65 Z232 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5654 u27 27) u38 38) u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2239,Z6446,Z2239,Z2239⟩,⟨Z3325,(R (R Z7073 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z392,(R (R Z4884 u42 42) u48 48),Z7779,Z392⟩,⟨(R Z1439 u60 60),Z6014,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u113 Z2519 113),Z6584,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3637,(R (R Z7299 u16 16) u80 80),Z3637,Z3637⟩⟩,⟨⟨(R Z586 u16 16),Z5197,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1632 u16 16),Z6146,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2714 113),Z6756,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3998,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4316,Z7550,(R u1 Z90 1)⟩,⟨Z994,(R Z5433 u100 100),Z994,Z994⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R Z6344 u16 16) u80 80),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨(R u124 Z3092 124),Z6861,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z287,Z4736,(R Z7677 u88 88),Z287⟩,⟨(R Z1196 u88 88),(R (R (R Z5701 u27 27) u48 48) u91 91),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2281,(R Z6478 u88 88),Z2281,Z2281⟩,⟨Z3385,Z7128,Z3385,Z3385⟩⟩,⟨⟨Z488,(R (R Z4967 u27 27) u91 91),Z7818,Z488⟩,⟨(R u93 Z1486 93),Z6046,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2552 113),Z6616,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3732,(R Z7336 u88 88),Z3732,Z3732⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5235 u27 27) u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1735 u38 38),Z6192,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2815 120),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨(R (R Z4074 u27 27) u91 91),(R (R Z7445 u16 16) u80 80),(R (R Z4074 u27 27) u91 91),(R (R Z4074 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4417,Z7590,(R u65 Z128 65)⟩,⟨Z1017,(R Z5494 u48 48),Z1017,Z1017⟩,⟨Z2171,Z6380,Z2171,Z2171⟩,⟨(R u62 Z3169 62),(R Z6920 u88 88),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4787 u27 27) u91 91),Z7714,(R u39 Z320 39)⟩,⟨(R Z1226 u56 56),(R (R Z5810 u38 38) u48 48),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u109 Z2412 109),Z6512,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3488,Z7156,Z3488,Z3488⟩⟩,⟨⟨Z508,(R Z5074 u14 14),Z508,Z508⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6078,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2589 49),Z6658,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3817,Z7369,Z3817,Z3817⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5280 u38 38) u48 48),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1815 u100 100),(R (R Z6236 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2883 120),Z6801,(R u120 Z2883 120),(R u120 Z2883 120)⟩,⟨(R Z4148 u14 14),(R (R Z7462 u16 16) u80 80),(R Z4148 u14 14),(R Z4148 u14 14)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4167 u14 14),(R (R Z7467 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5314,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,(R Z6246 u88 88),Z1822,Z1822⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6808,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z156,(R (R Z4470 u27 27) u91 91),Z7605,Z156⟩,⟨Z1025,(R (R Z5521 u27 27) u91 91),Z1025,Z1025⟩,⟨(R Z2183 u110 110),Z6390,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3235 u47 47) u61 61),(R (R Z6944 u16 16) u80 80),(R (R Z3235 u47 47) u61 61),(R (R Z3235 u47 47) u61 61)⟩⟩,⟨⟨Z332,Z4799,Z7736,Z332⟩,⟨(R Z1304 u91 91),Z5958,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2467,Z6526,Z2467,Z2467⟩,⟨Z3496,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z519,(R Z5082 u14 14),Z519,Z519⟩,⟨(R u93 Z1528 93),Z6088,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2604 113),Z6668,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3847,Z7378,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4250,(R (R Z7488 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z924,(R Z5345 u42 42),Z924,Z924⟩,⟨Z1838,Z6284,Z1838,Z1838⟩,⟨(R u124 Z2987 124),(R Z6827 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z181,(R Z4528 u42 42),(R Z7639 u88 88),Z181⟩,⟨(R u93 Z1083 93),(R (R Z5592 u27 27) u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2224,Z6424,Z2224,Z2224⟩,⟨Z3300,Z7021,Z3300,Z3300⟩⟩,⟨⟨Z363,(R (R (R Z4839 u27 27) u91 91) u100 100),Z7762,Z363⟩,⟨Z1355,Z5992,Z1355,Z1355⟩,⟨(R u113 Z2507 113),Z6562,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3585,Z7264,Z3585,Z3585⟩⟩,⟨⟨Z565,(R Z5142 u14 14),Z565,Z565⟩,⟨(R u93 Z1594 93),(R Z6124 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6730,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3884,(R (R Z7414 u16 16) u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4278 u38 38),Z7521,(R u65 Z63 65)⟩,⟨Z972,(R Z5381 u100 100),Z972,Z972⟩,⟨(R Z1976 u110 110),(R (R Z6320 u16 16) u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u124 Z3081 124),Z6849,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4618 u38 38),(R Z7658 u88 88),(R Z270 u38 38)⟩,⟨(R Z1147 u88 88),(R (R (R (R Z5663 u27 27) u38 38) u91 91) u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),(R Z6456 u88 88),(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,⟨Z3337,(R (R Z7080 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4923,Z7786,(R (R Z404 u80 80) u88 88)⟩,⟨(R u124 Z1455 124),Z6024,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2525 49),Z6594,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3647,(R (R Z7306 u16 16) u80 80),Z3647,Z3647⟩⟩,⟨⟨Z599,Z5211,Z599,Z599⟩,⟨(R (R Z1657 u80 80) u88 88),Z6156,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z6764 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,⟨(R Z4012 u100 100),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z4012 u100 100),(R Z4012 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4330 u100 100),(R Z7567 u88 88),(R u1 Z101 1)⟩,⟨Z999,(R (R (R Z5449 u27 27) u48 48) u91 91),Z999,Z999⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6354 u88 88),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u124 Z3097 124),Z6867,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z293,(R Z4753 u14 14),Z7689,Z293⟩,⟨Z1202,(R (R Z5720 u38 38) u48 48),Z1202,Z1202⟩,⟨(R u109 Z2319 109),(R Z6488 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3420,Z7137,Z3420,Z3420⟩⟩,⟨⟨Z496,(R (R Z4991 u27 27) u91 91),Z7826,Z496⟩,⟨(R u93 Z1491 93),(R Z6056 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2557 113),Z6628,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3774,(R Z7342 u88 88),Z3774,Z3774⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5248 u27 27) u91 91) u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1760 u100 100),Z6202,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2831,(R (R Z6786 u16 16) u80 80),Z2831,Z2831⟩,⟨(R Z4086 u38 38),(R (R Z7451 u16 16) u80 80),(R Z4086 u38 38),(R Z4086 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4194,(R (R Z7473 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5318 u38 38),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1826,Z6256,Z1826,Z1826⟩,⟨(R u113 Z2921 113),Z6812,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z161,(R (R (R Z4487 u27 27) u42 42) u91 91),Z7613,Z161⟩,⟨Z1035,(R (R Z5531 u27 27) u91 91),Z1035,Z1035⟩,⟨(R Z2188 u110 110),Z6398,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3259,(R Z6959 u88 88),Z3259,Z3259⟩⟩,⟨⟨Z347,(R Z4806 u42 42),Z7741,Z347⟩,⟨Z1322,Z5966,Z1322,Z1322⟩,⟨(R (R Z2483 u80 80) u110 110),Z6538,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3503,(R (R Z7194 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z542,(R (R Z5092 u14 14) u100 100),Z542,Z542⟩,⟨(R u93 Z1534 93),Z6096,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2614 113),Z6678,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3852,(R (R Z7398 u16 16) u80 80),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z35,Z4256,Z7494,Z35⟩,⟨Z931,(R (R (R Z5354 u27 27) u38 38) u91 91),Z931,Z931⟩,⟨Z1951,(R (R Z6296 u16 16) u80 80),Z1951,Z1951⟩,⟨Z3011,Z6831,Z3011,Z3011⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4554 u38 38) u100 100),(R Z7643 u88 88),(R Z190 u100 100)⟩,⟨Z1108,Z5607,Z1108,Z1108⟩,⟨Z2231,Z6432,Z2231,Z2231⟩,⟨(R u120 Z3310 120),Z7061,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z372,(R (R (R Z4844 u27 27) u48 48) u91 91),Z7771,Z372⟩,⟨Z1359,Z6000,Z1359,Z1359⟩,⟨(R u113 Z2511 113),Z6570,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,Z7277,Z3615,Z3615⟩⟩,⟨⟨Z573,(R (R (R Z5152 u14 14) u48 48) u100 100),Z573,Z573⟩,⟨Z1611,Z6132,Z1611,Z1611⟩,⟨(R u120 Z2667 120),Z6739,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3974,(R (R Z7420 u16 16) u80 80),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4293 u48 48),Z7532,(R u65 Z67 65)⟩,⟨(R Z986 u91 91),Z5418,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u39 Z1996 39),(R (R Z6328 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3085 124),Z6854,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z277,(R (R Z4656 u42 42) u48 48),(R Z7666 u88 88),Z277⟩,⟨Z1158,(R (R (R Z5671 u27 27) u91 91) u100 100),Z1158,Z1158⟩,⟨Z2269,(R Z6464 u88 88),Z2269,Z2269⟩,⟨Z3353,(R Z7095 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z434 65),(R Z4942 u100 100),Z7797,(R u65 Z434 65)⟩,⟨(R Z1460 u91 91),Z6032,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u49 Z2529 49),Z6602,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3686,Z7314,Z3686,Z3686⟩⟩,⟨⟨Z606,(R (R Z5223 u27 27) u91 91),Z606,Z606⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6174 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2772 120),Z6771,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨(R Z4022 u42 42),(R (R Z7436 u16 16) u80 80),(R Z4022 u42 42),(R Z4022 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4378,(R Z7572 u88 88),(R u65 Z115 65)⟩,⟨Z1003,Z5463,Z1003,Z1003⟩,⟨(R u109 Z2121 109),Z6362,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3101 124),Z6873,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z297,(R (R Z4772 u27 27) u91 91),Z7697,Z297⟩,⟨Z1207,(R (R Z5768 u42 42) u100 100),Z1207,Z1207⟩,⟨(R u109 Z2323 109),Z6496,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3432,Z7144,Z3432,Z3432⟩⟩,⟨⟨Z500,(R (R Z5001 u27 27) u91 91),Z500,Z500⟩,⟨(R u93 Z1495 93),Z6064,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2576 49),Z6638,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3797,Z7351,Z3797,Z3797⟩⟩,⟨⟨(R Z722 u110 110),(R (R (R Z5253 u27 27) u48 48) u91 91),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1765,Z6212,Z1765,Z1765⟩,⟨(R u120 Z2869 120),(R (R Z6791 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨(R Z4095 u42 42),(R (R Z7455 u16 16) u80 80),(R Z4095 u42 42),(R Z4095 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4212,(R (R Z7477 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z904,Z5329,Z904,Z904⟩,⟨Z1830,Z6264,Z1830,Z1830⟩,⟨Z2942,(R Z6819 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z165,(R (R (R Z4496 u27 27) u48 48) u91 91),Z7622,Z165⟩,⟨Z1039,Z5541,Z1039,Z1039⟩,⟨Z2199,Z6408,Z2199,Z2199⟩,⟨Z3264,(R Z6980 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R Z351 u103 103),(R Z4816 u100 100),Z7745,(R Z351 u103 103)⟩,⟨Z1336,Z5976,Z1336,Z1336⟩,⟨(R u49 Z2490 49),Z6546,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3540,(R (R Z7200 u16 16) u80 80),Z3540,Z3540⟩⟩,⟨⟨Z551,(R (R Z5106 u14 14) u38 38),Z551,Z551⟩,⟨(R u29 Z1557 29),Z6108,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2628,Z6694,Z2628,Z2628⟩,⟨Z3861,(R (R Z7403 u16 16) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4262,Z7500,(R u1 Z39 1)⟩,⟨Z936,(R Z5363 u100 100),Z936,Z936⟩,⟨Z1962,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1962,Z1962⟩,⟨(R u124 Z3026 124),Z6840,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4564 u42 42) u100 100),(R Z7649 u88 88),(R u1 Z195 1)⟩,⟨Z1127,(R (R Z5633 u42 42) u48 48),Z1127,Z1127⟩,⟨Z2236,Z6440,Z2236,Z2236⟩,⟨Z3320,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z380,(R (R Z4861 u42 42) u100 100),Z7775,Z380⟩,⟨Z1427,Z6008,Z1427,Z1427⟩,⟨(R u113 Z2515 113),Z6578,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3632,(R (R Z7296 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨Z580,Z5193,Z580,Z580⟩,⟨(R Z1629 u16 16),Z6140,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2682 49),Z6747,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3983,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4312,Z7546,(R u65 Z71 65)⟩,⟨Z991,Z5425,Z991,Z991⟩,⟨(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R Z6336 u16 16) u80 80),(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R u39 (R Z2003 u37 37) 39) u47 47)⟩,⟨(R u124 Z3089 124),Z6858,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z284,(R Z4706 u48 48),(R Z7671 u88 88),Z284⟩,⟨Z1193,(R (R (R (R Z5688 u27 27) u42 42) u48 48) u91 91),Z1193,Z1193⟩,⟨Z2275,(R Z6472 u88 88),Z2275,Z2275⟩,⟨Z3373,(R Z7111 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z459,(R (R Z4954 u27 27) u91 91),Z7807,Z459⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6040,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2549 113),Z6610,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3725,(R Z7333 u88 88),Z3725,Z3725⟩⟩,⟨⟨(R Z613 u80 80),Z5229,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6182,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2787,Z6778,Z2787,Z2787⟩,⟨(R Z4051 u14 14),(R (R Z7442 u16 16) u80 80),(R Z4051 u14 14),(R Z4051 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4386 u38 38),Z7578,(R u65 Z125 65)⟩,⟨Z1007,(R (R Z5476 u38 38) u48 48),Z1007,Z1007⟩,⟨Z2164,Z6374,Z2164,Z2164⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6880,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z308,Z4784,Z7705,Z308⟩,⟨Z1215,(R (R (R Z5797 u38 38) u42 42) u48 48),Z1215,Z1215⟩,⟨(R (R u109 Z2328 109) u110 110),Z6504,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3463,Z7152,Z3463,Z3463⟩⟩,⟨⟨Z504,(R Z5067 u14 14),Z504,Z504⟩,⟨(R u93 Z1499 93),Z6072,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2586 49),Z6652,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3813,Z7362,Z3813,Z3813⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z5263 u48 48),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6224,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 Z2877 120),Z6795,(R u120 Z2877 120),(R u120 Z2877 120)⟩,⟨(R Z4136 u14 14),(R (R Z7459 u16 16) u80 80),(R Z4136 u14 14),(R Z4136 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4226 u42 42),(R (R Z7484 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z920,(R Z5335 u48 48),Z920,Z920⟩,⟨Z1834,Z6272,Z1834,Z1834⟩,⟨(R u124 Z2975 124),(R Z6823 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z173,(R Z4519 u38 38),(R Z7634 u88 88),Z173⟩,⟨(R u93 Z1070 93),(R Z5572 u48 48),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2219,Z6416,Z2219,Z2219⟩,⟨(R u124 Z3296 124),Z7002,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z356,(R Z4821 u48 48),Z7749,Z356⟩,⟨Z1348,(R Z5984 u88 88),Z1348,Z1348⟩,⟨(R u49 Z2499 49),Z6554,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3547,Z7240,Z3547,Z3547⟩⟩,⟨⟨(R Z561 u91 91),(R (R (R Z5132 u14 14) u27 27) u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1581 93),Z6116,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2651 u56 56),(R (R Z6716 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3875,(R (R Z7409 u16 16) u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4270,(R Z7506 u88 88),(R u1 Z43 1)⟩,⟨(R Z960 u27 27),(R (R Z5373 u38 38) u100 100),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1971 u110 110),(R (R Z6312 u16 16) u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u124 Z3033 124),Z6845,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4595 u38 38) u42 42),(R Z7653 u88 88),(R u65 Z233 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5656 u27 27) u42 42) u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2240,Z6448,Z2240,Z2240⟩,⟨Z3326,(R (R Z7074 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4888 u42 42),Z7781,(R (R Z400 u80 80) u88 88)⟩,⟨Z1450,Z6016,Z1450,Z1450⟩,⟨(R u113 Z2521 113),Z6586,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3639,(R (R Z7300 u16 16) u80 80),Z3639,Z3639⟩⟩,⟨⟨(R Z590 u16 16),(R Z5198 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6148,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2719 113),Z6757,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R (R Z4002 u27 27) u91 91),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R Z4002 u27 27) u91 91),(R (R Z4002 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4318,Z7551,(R u1 Z91 1)⟩,⟨Z995,(R Z5436 u42 42),Z995,Z995⟩,⟨(R u120 Z2070 120),(R (R Z6346 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z3093 124),Z6862,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z288,Z4737,(R Z7684 u88 88),Z288⟩,⟨(R Z1197 u88 88),(R Z5711 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u124 Z2284 124),(R Z6480 u88 88),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3395,Z7129,Z3395,Z3395⟩⟩,⟨⟨Z489,(R Z4974 u48 48),Z7821,Z489⟩,⟨(R u93 Z1487 93),Z6048,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2553 113),Z6618,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3756,(R Z7337 u88 88),Z3756,Z3756⟩⟩,⟨⟨(R Z617 u80 80),(R Z5238 u38 38),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1736 u42 42),Z6194,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2817 120),(R (R Z6782 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z4078,(R (R Z7446 u16 16) u80 80),Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4419,Z7596,(R u65 Z129 65)⟩,⟨Z1018,(R Z5502 u48 48),Z1018,Z1018⟩,⟨Z2176,Z6382,Z2176,Z2176⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6925,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z321,Z4788,Z7716,Z321⟩,⟨(R Z1227 u56 56),(R (R Z5846 u42 42) u48 48),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 Z2420 109),Z6516,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3489,Z7157,Z3489,Z3489⟩⟩,⟨⟨Z509,(R (R (R Z5076 u14 14) u27 27) u91 91),Z509,Z509⟩,⟨(R u29 Z1505 29),Z6080,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2590 49),Z6660,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3823,Z7371,Z3823,Z3823⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5293 u42 42) u48 48),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1817 u103 103),Z6238,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2887 120),Z6803,(R u120 Z2887 120),(R u120 Z2887 120)⟩,⟨(R (R Z4152 u14 14) u100 100),(R (R Z7463 u16 16) u80 80),(R (R Z4152 u14 14) u100 100),(R (R Z4152 u14 14) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4187 u14 14),(R (R Z7468 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5315 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1823,(R Z6248 u88 88),Z1823,Z1823⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6809,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z158,(R (R (R Z4476 u27 27) u91 91) u100 100),Z7607,Z158⟩,⟨Z1029,(R (R (R Z5522 u27 27) u91 91) u100 100),Z1029,Z1029⟩,⟨(R Z2184 u110 110),Z6392,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3254,(R (R Z6945 u16 16) u80 80),Z3254,Z3254⟩⟩,⟨⟨Z334,Z4802,Z7738,Z334⟩,⟨Z1307,Z5960,Z1307,Z1307⟩,⟨Z2469,Z6528,Z2469,Z2469⟩,⟨Z3498,(R (R Z7191 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z525,(R (R Z5083 u14 14) u48 48),Z525,Z525⟩,⟨(R u93 Z1529 93),Z6090,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2605 113),Z6672,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3848,Z7382,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4251,(R Z7489 u88 88),(R u65 Z31 65)⟩,⟨Z926,(R Z5347 u48 48),Z926,Z926⟩,⟨(R u109 Z1905 109),Z6288,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2988 124),(R Z6828 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z184,Z4532,(R Z7640 u88 88),Z184⟩,⟨Z1091,(R (R (R Z5593 u27 27) u48 48) u91 91),Z1091,Z1091⟩,⟨Z2225,Z6426,Z2225,Z2225⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7022,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z365,(R (R (R Z4840 u27 27) u38 38) u91 91),Z7765,Z365⟩,⟨Z1356,Z5994,Z1356,Z1356⟩,⟨(R u113 Z2508 113),Z6564,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,Z7266,Z3591,Z3591⟩⟩,⟨⟨Z567,(R (R Z5143 u14 14) u48 48),Z567,Z567⟩,⟨(R u93 Z1595 93),Z6126,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 Z2661 120),(R (R Z6733 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3885,(R (R Z7415 u16 16) u80 80),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4280 u38 38),Z7522,(R u65 Z64 65)⟩,⟨(R Z983 u91 91),(R (R Z5398 u42 42) u48 48),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u39 Z1983 39),(R (R Z6322 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z3082 124),Z6850,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),(R Z4620 u38 38),(R Z7659 u88 88),(R (R Z273 u14 14) u38 38)⟩,⟨Z1148,(R (R (R (R Z5665 u27 27) u42 42) u91 91) u100 100),Z1148,Z1148⟩,⟨(R (R (R Z2265 u42 42) u48 48) u60 60),(R Z6458 u88 88),(R (R (R Z2265 u42 42) u48 48) u60 60),(R (R (R Z2265 u42 42) u48 48) u60 60)⟩,⟨Z3339,(R (R Z7081 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4925 u27 27) u91 91),Z7790,(R (R Z405 u80 80) u88 88)⟩,⟨(R u124 Z1457 124),Z6026,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2526 49),Z6596,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3649,(R Z7308 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z600,(R Z5212 u100 100),Z600,Z600⟩,⟨(R (R Z1658 u80 80) u88 88),Z6164,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u120 Z2763 120),(R Z6767 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨(R Z4014 u38 38),(R (R (R Z7433 u16 16) u80 80) u88 88),(R Z4014 u38 38),(R Z4014 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4334 u38 38),(R Z7568 u88 88),(R u1 Z102 1)⟩,⟨Z1000,(R Z5455 u38 38),Z1000,Z1000⟩,⟨(R u109 Z2110 109),(R Z6356 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3098 124),Z6868,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z294,Z4768,Z7690,Z294⟩,⟨Z1203,(R (R Z5733 u42 42) u48 48),Z1203,Z1203⟩,⟨(R u109 Z2320 109),(R Z6490 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3422,Z7138,Z3422,Z3422⟩⟩,⟨⟨Z497,(R (R (R Z4993 u27 27) u38 38) u91 91),Z7829,Z497⟩,⟨(R u93 Z1492 93),Z6058,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2558 113),Z6630,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3793,Z7344,Z3793,Z3793⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R (R Z5249 u27 27) u38 38) u91 91),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1761 u100 100),Z6204,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2839 u103 103),(R (R Z6787 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨(R Z4087 u38 38),(R (R Z7452 u16 16) u80 80),(R Z4087 u38 38),(R Z4087 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4198,(R (R Z7474 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5321,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1827,Z6258,Z1827,Z1827⟩,⟨(R u113 Z2927 113),Z6813,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z162,(R (R Z4490 u27 27) u91 91),Z7614,Z162⟩,⟨(R Z1036 u88 88),(R Z5533 u38 38),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2189,(R Z6402 u88 88),Z2189,Z2189⟩,⟨Z3260,(R Z6971 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R Z348 u103 103),(R Z4808 u48 48),Z7742,(R Z348 u103 103)⟩,⟨Z1323,(R (R Z5970 u16 16) u80 80),Z1323,Z1323⟩,⟨(R (R Z2484 u80 80) u110 110),Z6540,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3505,(R (R Z7195 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z543,(R (R Z5093 u14 14) u38 38),Z543,Z543⟩,⟨Z1553,Z6102,Z1553,Z1553⟩,⟨(R u113 Z2615 113),Z6680,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3854,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4258,Z7495,(R u1 Z36 1)⟩,⟨Z932,(R (R (R Z5356 u27 27) u42 42) u91 91),Z932,Z932⟩,⟨Z1954,(R (R Z6298 u16 16) u80 80),Z1954,Z1954⟩,⟨(R Z3020 u60 60),Z6832,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4555 u38 38) u100 100),(R Z7644 u88 88),(R Z191 u100 100)⟩,⟨Z1111,(R (R Z5610 u42 42) u100 100),Z1111,Z1111⟩,⟨Z2232,Z6434,Z2232,Z2232⟩,⟨Z3317,Z7066,Z3317,Z3317⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4848 u27 27) u91 91),Z7772,(R Z375 u16 16)⟩,⟨Z1413,Z6002,Z1413,Z1413⟩,⟨(R u113 Z2512 113),Z6572,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,Z7278,Z3616,Z3616⟩⟩,⟨⟨Z574,(R (R (R Z5158 u14 14) u38 38) u42 42),Z574,Z574⟩,⟨Z1624,Z6134,Z1624,Z1624⟩,⟨(R u124 Z2669 124),Z6740,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3976,(R (R Z7421 u16 16) u80 80),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4294 u48 48),Z7533,(R u65 Z68 65)⟩,⟨(R Z988 u91 91),Z5420,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R Z6330 u16 16) u80 80),(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,⟨(R u124 Z3086 124),Z6855,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z281,(R Z4671 u42 42),(R Z7667 u88 88),Z281⟩,⟨Z1167,(R (R (R Z5674 u27 27) u38 38) u91 91),Z1167,Z1167⟩,⟨(R u124 Z2271 124),(R Z6466 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3355,Z7100,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z441 65),(R Z4945 u42 42),Z7798,(R u65 Z441 65)⟩,⟨(R u29 Z1468 29),Z6034,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2530 49),Z6604,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3691,Z7318,Z3691,Z3691⟩⟩,⟨⟨Z607,Z5224,Z607,Z607⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6176 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2773 120),Z6772,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z4026,(R (R Z7437 u16 16) u80 80),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4380,(R Z7573 u88 88),(R u65 Z116 65)⟩,⟨Z1004,(R (R Z5464 u38 38) u100 100),Z1004,Z1004⟩,⟨(R u109 Z2122 109),Z6364,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3102 124),Z6874,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z298,Z4773,Z7698,Z298⟩,⟨Z1209,(R (R Z5774 u48 48) u100 100),Z1209,Z1209⟩,⟨(R u109 Z2324 109),Z6498,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,Z7145,Z3434,Z3434⟩⟩,⟨⟨Z501,(R Z5007 u48 48),Z501,Z501⟩,⟨(R u93 Z1496 93),Z6066,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2577 49),Z6640,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3799,Z7353,Z3799,Z3799⟩⟩,⟨⟨Z724,(R (R Z5257 u27 27) u91 91),Z724,Z724⟩,⟨(R u39 Z1770 39),Z6216,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u120 Z2871 120),(R (R Z6792 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩,⟨Z4119,(R (R Z7456 u16 16) u80 80),Z4119,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4216 u100 100),(R (R Z7478 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z905,(R Z5330 u100 100),Z905,Z905⟩,⟨Z1831,Z6266,Z1831,Z1831⟩,⟨Z2946,(R Z6820 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z166,(R Z4514 u100 100),Z7629,Z166⟩,⟨(R Z1040 u88 88),(R (R Z5544 u42 42) u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2209,Z6410,Z2209,Z2209⟩,⟨(R u62 Z3268 62),Z6984,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4817 u38 38),Z7746,(R Z352 u103 103)⟩,⟨Z1344,Z5978,Z1344,Z1344⟩,⟨(R u49 Z2494 49),Z6548,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3542,(R Z7227 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z556,(R (R Z5110 u14 14) u48 48),Z556,Z556⟩,⟨(R u29 Z1567 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2644,Z6696,Z2644,Z2644⟩,⟨Z3866,(R (R Z7404 u16 16) u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4265 u27 27) u91 91),(R Z7501 u88 88),(R u1 Z40 1)⟩,⟨(R Z957 u27 27),(R Z5364 u38 38),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1963,(R (R Z6306 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u124 Z3028 124),Z6841,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4587 u100 100),(R Z7650 u88 88),(R u65 Z221 65)⟩,⟨Z1128,(R Z5638 u48 48),Z1128,Z1128⟩,⟨Z2237,Z6442,Z2237,Z2237⟩,⟨Z3323,(R (R Z7071 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z383,(R Z4862 u100 100),Z7776,Z383⟩,⟨Z1430,Z6010,Z1430,Z1430⟩,⟨(R u113 Z2516 113),Z6580,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3633,(R (R Z7297 u16 16) u80 80),Z3633,Z3633⟩⟩,⟨⟨Z581,Z5194,Z581,Z581⟩,⟨(R Z1630 u16 16),Z6142,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2708 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3991,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3991,Z3991⟩⟩⟩,⟨⟨⟨Z88,Z4314,Z7547,Z88⟩,⟨Z992,(R Z5426 u48 48),Z992,Z992⟩,⟨Z2030,(R (R Z6340 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u124 Z3090 124),Z6859,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z285,Z4734,(R Z7672 u88 88),Z285⟩,⟨Z1194,(R (R (R Z5693 u27 27) u48 48) u91 91),Z1194,Z1194⟩,⟨(R u124 Z2278 124),(R Z6474 u88 88),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3375,(R Z7113 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z483 u42 42),Z4955,Z7814,(R Z483 u42 42)⟩,⟨(R u93 Z1484 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2550 113),Z6612,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3726,(R Z7334 u88 88),Z3726,Z3726⟩⟩,⟨⟨(R Z614 u80 80),(R Z5230 u48 48),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1712,Z6184,Z1712,Z1712⟩,⟨(R u39 Z2801 39),(R (R Z6779 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩,⟨Z4056,(R (R Z7443 u16 16) u80 80),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4388 u38 38),Z7582,(R u65 Z126 65)⟩,⟨Z1008,(R Z5480 u38 38),Z1008,Z1008⟩,⟨Z2166,Z6376,Z2166,Z2166⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6882,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u39 Z309 39),Z4785,Z7706,(R u39 Z309 39)⟩,⟨Z1218,(R (R Z5801 u38 38) u42 42),Z1218,Z1218⟩,⟨(R u109 Z2409 109),Z6506,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3464,Z7153,Z3464,Z3464⟩⟩,⟨⟨Z506,(R (R Z5068 u14 14) u48 48),Z506,Z506⟩,⟨(R u29 Z1501 29),Z6074,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2587 49),Z6654,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3814,Z7363,Z3814,Z3814⟩⟩,⟨⟨Z767,(R Z5271 u100 100),Z767,Z767⟩,⟨(R (R Z1813 u100 100) u103 103),Z6228,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 Z2878 120),Z6797,(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨(R (R (R Z4142 u14 14) u27 27) u91 91),(R (R Z7460 u16 16) u80 80),(R (R (R Z4142 u14 14) u27 27) u91 91),(R (R (R Z4142 u14 14) u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4227 u42 42),(R (R Z7485 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z921,(R (R Z5340 u27 27) u91 91),Z921,Z921⟩,⟨Z1835,Z6276,Z1835,Z1835⟩,⟨(R u124 Z2976 124),(R Z6824 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z175,(R Z4520 u38 38),(R Z7635 u88 88),Z175⟩,⟨(R u93 Z1076 93),(R Z5580 u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2220,Z6418,Z2220,Z2220⟩,⟨(R u124 Z3297 124),Z7008,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z357,(R (R Z4826 u27 27) u91 91),Z7753,Z357⟩,⟨Z1349,Z5986,Z1349,Z1349⟩,⟨(R u49 Z2503 49),Z6556,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3550,Z7257,Z3550,Z3550⟩⟩,⟨⟨(R Z562 u91 91),(R (R (R (R Z5133 u14 14) u27 27) u48 48) u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1582 93),Z6118,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2652 u60 60),(R Z6719 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3880,(R (R Z7410 u16 16) u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4272,(R Z7509 u88 88),(R u1 Z44 1)⟩,⟨(R Z962 u27 27),(R (R Z5375 u42 42) u100 100),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1972 u110 110),(R (R Z6314 u16 16) u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3051 u91 91),Z6846,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z244,(R Z4599 u38 38),(R Z7654 u88 88),Z244⟩,⟨(R Z1144 u88 88),(R (R Z5657 u27 27) u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2241,(R Z6450 u88 88),Z2241,Z2241⟩,⟨Z3328,(R (R Z7075 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z401 u80 80),(R Z4910 u14 14),Z7782,(R Z401 u80 80)⟩,⟨Z1451,Z6018,Z1451,Z1451⟩,⟨Z2522,Z6588,Z2522,Z2522⟩,⟨Z3641,(R (R Z7301 u16 16) u80 80),Z3641,Z3641⟩⟩,⟨⟨Z593,(R Z5203 u48 48),Z593,Z593⟩,⟨(R Z1654 u88 88),Z6150,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2720 113),Z6758,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4006,(R (R (R Z7429 u16 16) u80 80) u88 88),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4322 u27 27) u91 91),Z7552,(R u1 Z92 1)⟩,⟨Z996,(R Z5438 u48 48),Z996,Z996⟩,⟨Z2071,(R (R Z6348 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u124 Z3094 124),Z6863,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z289,Z4738,(R Z7686 u88 88),Z289⟩,⟨(R Z1198 u88 88),(R (R Z5712 u48 48) u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u124 Z2287 124),(R Z6482 u88 88),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3397,Z7130,Z3397,Z3397⟩⟩,⟨⟨Z491,(R (R Z4979 u27 27) u91 91),Z7822,Z491⟩,⟨(R u93 Z1488 93),Z6050,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2554 113),Z6620,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3763,(R Z7338 u88 88),Z3763,Z3763⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5242 u48 48),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6196,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u120 Z2818 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z4080,(R (R Z7447 u16 16) u80 80),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4422 u27 27) u91 91),Z7598,(R u65 Z130 65)⟩,⟨Z1019,(R (R Z5509 u27 27) u91 91),Z1019,Z1019⟩,⟨Z2177,Z6384,Z2177,Z2177⟩,⟨Z3211,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z328,(R Z4789 u100 100),Z7733,Z328⟩,⟨(R u93 Z1286 93),(R Z5856 u48 48),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2421 109),Z6518,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3491,Z7158,Z3491,Z3491⟩⟩,⟨⟨Z511,(R (R Z5078 u14 14) u100 100),Z511,Z511⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6082,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2591 49),Z6662,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3830,Z7372,Z3830,Z3830⟩⟩,⟨⟨(R Z773 u80 80),Z5302,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1819,Z6240,Z1819,Z1819⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6805,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,⟨(R (R Z4155 u14 14) u38 38),(R (R Z7464 u16 16) u80 80),(R (R Z4155 u14 14) u38 38),(R (R Z4155 u14 14) u38 38)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4188 u14 14),(R (R Z7469 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5316,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,Z6252,Z1824,Z1824⟩,⟨Z2893,Z6810,Z2893,Z2893⟩⟩,⟨⟨Z159,(R (R (R Z4479 u27 27) u38 38) u91 91),Z7611,Z159⟩,⟨Z1030,(R (R Z5526 u27 27) u91 91),Z1030,Z1030⟩,⟨(R Z2185 u110 110),Z6394,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3255,(R Z6947 u88 88),Z3255,Z3255⟩⟩,⟨⟨Z340,(R Z4803 u100 100),Z7739,Z340⟩,⟨Z1309,Z5962,Z1309,Z1309⟩,⟨Z2478,Z6534,Z2478,Z2478⟩,⟨Z3500,(R (R Z7192 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z536 u27 27),(R Z5087 u14 14),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1531 93),Z6092,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2612 113),Z6674,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3849,Z7383,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4252,Z7490,(R u65 Z32 65)⟩,⟨Z927,(R (R Z5352 u27 27) u91 91),Z927,Z927⟩,⟨(R u109 Z1906 109),Z6292,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2997 u126 126),Z6829,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z188,(R Z4534 u48 48),(R Z7641 u88 88),Z188⟩,⟨Z1095,(R Z5599 u38 38),Z1095,Z1095⟩,⟨Z2229,Z6428,Z2229,Z2229⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7053 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z366,(R (R (R Z4842 u27 27) u42 42) u91 91),Z7769,Z366⟩,⟨Z1357,Z5996,Z1357,Z1357⟩,⟨(R u113 Z2509 113),Z6566,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,Z7267,Z3613,Z3613⟩⟩,⟨⟨Z568,(R (R (R Z5148 u14 14) u38 38) u100 100),Z568,Z568⟩,⟨(R Z1604 u91 91),Z6128,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u124 Z2663 124),(R Z6736 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3886,(R (R Z7417 u16 16) u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4286 u42 42),Z7524,(R u65 Z65 65)⟩,⟨(R Z984 u91 91),(R Z5403 u48 48),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u39 Z1984 39),(R (R Z6324 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z3083 124),Z6851,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z275,(R Z4651 u42 42),(R Z7660 u88 88),Z275⟩,⟨Z1154,(R (R (R Z5666 u27 27) u91 91) u100 100),Z1154,Z1154⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6460 u88 88),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3351,(R Z7083 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z406,(R (R Z4940 u27 27) u91 91),Z7793,Z406⟩,⟨(R u124 Z1458 124),Z6028,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2527 49),Z6598,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3651,Z7311,Z3651,Z3651⟩⟩,⟨⟨Z601,(R Z5217 u48 48),Z601,Z601⟩,⟨Z1659,Z6168,Z1659,Z1659⟩,⟨(R u120 Z2764 120),Z6769,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨(R Z4015 u38 38),(R (R Z7434 u16 16) u80 80),(R Z4015 u38 38),(R Z4015 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4336 u38 38),(R Z7570 u88 88),(R u1 Z103 1)⟩,⟨Z1001,Z5458,Z1001,Z1001⟩,⟨(R u109 Z2115 109),Z6358,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3099 124),Z6869,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z295,Z4769,Z7691,Z295⟩,⟨Z1204,Z5742,Z1204,Z1204⟩,⟨(R u109 Z2321 109),(R Z6492 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,Z7139,Z3427,Z3427⟩⟩,⟨⟨Z498,(R (R Z4996 u27 27) u91 91),Z7831,Z498⟩,⟨(R u93 Z1493 93),Z6060,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2574,Z6632,Z2574,Z2574⟩,⟨Z3794,Z7345,Z3794,Z3794⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R (R Z5251 u27 27) u42 42) u91 91),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R Z1762 u100 100),Z6208,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2867 120),(R (R Z6788 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨(R Z4088 u38 38),(R (R Z7453 u16 16) u80 80),(R Z4088 u38 38),(R Z4088 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4206 u27 27) u91 91),(R (R Z7475 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z883,(R Z5322 u48 48),Z883,Z883⟩,⟨Z1828,Z6260,Z1828,Z1828⟩,⟨(R u113 Z2933 113),Z6817,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z163,(R (R (R Z4494 u27 27) u48 48) u91 91),Z7617,Z163⟩,⟨(R Z1037 u88 88),Z5536,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2197,(R Z6404 u88 88),Z2197,Z2197⟩,⟨Z3261,(R Z6973 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4814 u27 27) u91 91),Z7743,(R Z349 u103 103)⟩,⟨Z1327,(R (R Z5972 u16 16) u80 80),Z1327,Z1327⟩,⟨(R (R Z2485 u80 80) u110 110),Z6542,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3506,(R (R Z7196 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z545,(R (R Z5097 u14 14) u48 48),Z545,Z545⟩,⟨(R u29 Z1555 29),Z6104,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2616 113),Z6690,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3855,(R (R Z7400 u16 16) u80 80),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4259,Z7496,(R u1 Z37 1)⟩,⟨Z933,(R (R Z5357 u27 27) u91 91),Z933,Z933⟩,⟨Z1956,(R (R Z6300 u16 16) u80 80),Z1956,Z1956⟩,⟨(R (R Z3021 u27 27) u60 60),Z6833,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4556 u38 38) u100 100),(R Z7645 u88 88),(R Z192 u100 100)⟩,⟨Z1114,(R Z5611 u100 100),Z1114,Z1114⟩,⟨Z2233,Z6436,Z2233,Z2233⟩,⟨Z3318,(R (R Z7068 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z377 u16 16),(R Z4854 u48 48),Z7773,(R Z377 u16 16)⟩,⟨Z1424,Z6004,Z1424,Z1424⟩,⟨(R u113 Z2513 113),Z6574,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3617,Z7291,Z3617,Z3617⟩⟩,⟨⟨Z575,(R Z5182 u14 14),Z575,Z575⟩,⟨(R Z1627 u16 16),Z6136,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6741,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,⟨(R Z3978 u14 14),(R (R Z7422 u16 16) u80 80),(R Z3978 u14 14),(R Z3978 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4296 u48 48),Z7537,(R u65 Z69 65)⟩,⟨Z989,(R Z5421 u100 100),Z989,Z989⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R Z6332 u16 16) u80 80),(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,⟨(R u124 Z3087 124),Z6856,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z282,Z4691,(R Z7668 u88 88),Z282⟩,⟨Z1172,(R (R (R (R Z5675 u27 27) u38 38) u48 48) u91 91),Z1172,Z1172⟩,⟨Z2272,(R Z6468 u88 88),Z2272,Z2272⟩,⟨Z3357,Z7106,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z447 65),Z4946,Z7802,(R u65 Z447 65)⟩,⟨(R u29 Z1469 29),Z6036,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2531 49),Z6606,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3719,Z7326,Z3719,Z3719⟩⟩,⟨⟨Z611,(R Z5225 u100 100),Z611,Z611⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6178,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2776 120),Z6773,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z4027,(R (R Z7438 u16 16) u80 80),Z4027,Z4027⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4382 u100 100),(R Z7575 u88 88),(R u65 Z117 65)⟩,⟨Z1005,(R Z5472 u100 100),Z1005,Z1005⟩,⟨(R u109 Z2128 109),Z6366,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3103 124),Z6875,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z299,(R Z4774 u100 100),Z7699,Z299⟩,⟨Z1212,(R Z5778 u100 100),Z1212,Z1212⟩,⟨(R u109 Z2325 109),Z6500,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,Z7146,Z3460,Z3460⟩⟩,⟨⟨Z502,(R (R Z5014 u42 42) u100 100),Z502,Z502⟩,⟨(R u93 Z1497 93),Z6068,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2578 49),Z6644,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3800,Z7354,Z3800,Z3800⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5259 u38 38),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1789,Z6218,Z1789,Z1789⟩,⟨(R u120 Z2872 120),Z6793,(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z4120,(R (R Z7457 u16 16) u80 80),Z4120,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4218 u38 38),(R (R Z7481 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z906,(R Z5331 u38 38),Z906,Z906⟩,⟨Z1832,Z6268,Z1832,Z1832⟩,⟨(R u62 Z2953 62),(R Z6821 u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z167,(R Z4516 u100 100),Z7631,Z167⟩,⟨(R Z1041 u88 88),(R Z5545 u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z2211 u41 41) u47 47),Z6412,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨(R (R (R Z3289 u48 48) u56 56) u60 60),Z6992,(R (R (R Z3289 u48 48) u56 56) u60 60),(R (R (R Z3289 u48 48) u56 56) u60 60)⟩⟩,⟨⟨Z353,(R Z4819 u42 42),Z7747,Z353⟩,⟨Z1345,Z5980,Z1345,Z1345⟩,⟨(R u49 Z2495 49),Z6550,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3545,(R Z7231 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R Z559 u91 91),(R (R (R (R Z5128 u14 14) u27 27) u91 91) u100 100),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1568 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6700,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3868,(R (R Z7405 u16 16) u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4266 u27 27) u91 91),(R Z7503 u88 88),(R u1 Z41 1)⟩,⟨(R Z958 u27 27),Z5367,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1966,(R (R Z6308 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u124 Z3030 124),Z6842,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4588 u100 100),(R Z7651 u88 88),(R u65 Z227 65)⟩,⟨Z1140,(R (R (R Z5653 u27 27) u91 91) u100 100),Z1140,Z1140⟩,⟨Z2238,Z6444,Z2238,Z2238⟩,⟨Z3324,(R (R Z7072 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z386,(R (R Z4869 u38 38) u42 42),Z7777,Z386⟩,⟨(R (R Z1437 u27 27) u60 60),Z6012,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u113 Z2517 113),Z6582,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3635,(R (R Z7298 u16 16) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z585,(R (R Z5196 u27 27) u91 91),Z585,Z585⟩,⟨(R Z1631 u16 16),Z6144,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2713 113),Z6755,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3994,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4315,Z7548,(R u1 Z89 1)⟩,⟨Z993,Z5430,Z993,Z993⟩,⟨(R u39 Z2037 39),(R (R Z6342 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3091 124),Z6860,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z286,Z4735,(R Z7673 u88 88),Z286⟩,⟨(R Z1195 u88 88),(R (R Z5697 u27 27) u91 91),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u124 Z2280 124),(R Z6476 u88 88),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3382,(R Z7117 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z486,(R Z4961 u48 48),Z7816,Z486⟩,⟨(R u93 Z1485 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2551 113),Z6614,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3729,(R Z7335 u88 88),Z3729,Z3729⟩⟩,⟨⟨Z615,Z5234,Z615,Z615⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6188 u88 88),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u39 Z2807 39),(R (R Z6780 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z4070,(R (R Z7444 u16 16) u80 80),Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4402 u48 48),Z7587,(R u65 Z127 65)⟩,⟨Z1009,(R (R Z5489 u42 42) u48 48),Z1009,Z1009⟩,⟨Z2170,Z6378,Z2170,Z2170⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6886 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u39 Z310 39),Z4786,Z7711,(R u39 Z310 39)⟩,⟨(R Z1224 u56 56),(R Z5806 u38 38),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z2411 109),Z6508,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3465,Z7154,Z3465,Z3465⟩⟩,⟨⟨Z507,(R Z5073 u14 14),Z507,Z507⟩,⟨(R u29 Z1502 29),Z6076,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2588 49),Z6656,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3816,Z7364,Z3816,Z3816⟩⟩,⟨⟨Z768,(R (R Z5278 u38 38) u42 42),Z768,Z768⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6234 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2880 120),Z6799,(R u120 Z2880 120),(R u120 Z2880 120)⟩,⟨(R Z4146 u14 14),(R (R Z7461 u16 16) u80 80),(R Z4146 u14 14),(R Z4146 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4231,(R (R Z7486 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z922,(R Z5342 u100 100),Z922,Z922⟩,⟨Z1836,Z6278,Z1836,Z1836⟩,⟨Z2982,(R Z6825 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z178,(R Z4526 u42 42),(R Z7636 u88 88),Z178⟩,⟨(R u93 Z1077 93),(R (R Z5587 u27 27) u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2222,Z6420,Z2222,Z2222⟩,⟨(R u120 Z3298 120),Z7015,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z359,Z4837,Z7754,Z359⟩,⟨Z1353,Z5988,Z1353,Z1353⟩,⟨(R u49 Z2505 49),Z6558,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3581,Z7258,Z3581,Z3581⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z5139 u14 14) u38 38),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1583 93),Z6120,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6720,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3881,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4274 u100 100),(R Z7511 u88 88),(R u1 Z45 1)⟩,⟨Z968,(R Z5376 u100 100),Z968,Z968⟩,⟨(R Z1974 u110 110),(R (R Z6316 u16 16) u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u124 Z3079 124),Z6847,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z247,(R (R Z4602 u38 38) u48 48),(R Z7655 u88 88),Z247⟩,⟨(R Z1145 u88 88),(R (R (R Z5658 u27 27) u48 48) u91 91),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2242,(R Z6452 u88 88),Z2242,Z2242⟩,⟨Z3333,(R (R Z7076 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4911 u14 14) u100 100),Z7784,(R Z402 u88 88)⟩,⟨(R u124 Z1452 124),Z6020,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2523 49),Z6590,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3642,(R (R Z7302 u16 16) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z594,Z5208,Z594,Z594⟩,⟨(R Z1655 u80 80),Z6152,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2731,Z6759,Z2731,Z2731⟩,⟨Z4008,(R (R (R Z7430 u16 16) u80 80) u88 88),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4326,Z7556,(R u1 Z99 1)⟩,⟨Z997,(R (R (R Z5444 u27 27) u91 91) u100 100),Z997,Z997⟩,⟨(R u120 Z2072 120),Z6350,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z3095 124),Z6864,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z290,(R (R Z4739 u27 27) u91 91),(R Z7687 u88 88),Z290⟩,⟨(R Z1199 u88 88),(R (R Z5718 u38 38) u42 42),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2290 u100 100),(R Z6484 u88 88),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3413,Z7131,Z3413,Z3413⟩⟩,⟨⟨Z492,Z4980,Z7823,Z492⟩,⟨(R u93 Z1489 93),Z6052,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2555 113),Z6622,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3765,(R Z7340 u88 88),Z3765,Z3765⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5246,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1755,Z6198,Z1755,Z1755⟩,⟨(R u120 Z2820 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨(R Z4082 u100 100),(R (R Z7448 u16 16) u80 80),(R Z4082 u100 100),(R Z4082 u100 100)⟩⟩⟩,⟨⟨⟨Z141,(R Z4442 u42 42),Z7599,Z141⟩,⟨Z1023,Z5510,Z1023,Z1023⟩,⟨Z2178,Z6386,Z2178,Z2178⟩,⟨Z3216,(R (R Z6938 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨Z329,(R Z4790 u38 38),Z7734,Z329⟩,⟨(R u93 Z1287 93),Z5954,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2424 109),Z6520,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3493,(R (R Z7173 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨Z512,(R (R Z5079 u14 14) u38 38),Z512,Z512⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6084,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2602 113),Z6664,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3842,Z7376,Z3842,Z3842⟩⟩,⟨⟨(R Z774 u80 80),(R Z5306 u48 48),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1820,Z6242,Z1820,Z1820⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6806 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,⟨(R (R Z4156 u14 14) u38 38),(R (R Z7465 u16 16) u80 80),(R (R Z4156 u14 14) u38 38),(R (R Z4156 u14 14) u38 38)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37660 ok37660)
