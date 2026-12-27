import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s15328 : Store4 := (node (node (node (node (node (lf 57349) (lf 7010591510958326464662) (lf 7449976939) (lf 16912449564)) (node (lf 11476787339) (lf 98530627489893313900199942) (lf 139104664461525) (lf 116561923440716)) (node (lf 1515657) (lf 53331750412361) (lf 3514795) (lf 137997836648456)) (node (lf 7315234829) (lf 16980353237) (lf 3342703) (lf 138005084799044))) (node (node (lf 2483101701) (lf 94905178124558540946620442) (lf 15906676941) (lf 112161729380396)) (node (lf 1216014783430647818) (lf 4899528713) (lf 140204310323383) (lf 139652339056726)) (node (lf 10773348923200854310916) (lf 120960574963860) (lf 3391773) (lf 1130533258238197772)) (node (lf 131403384938639) (lf 1925349) (lf 3506559) (lf 1130533264412213352))) (node (node (lf 2617319431) (lf 4094074909) (lf 17114718383) (lf 12080119860)) (node (lf 14295408773) (lf 1044949476249747592) (lf 958521) (lf 819754099502661684)) (node (lf 100617059377319) (lf 1108003719927611542) (lf 3408193) (lf 1130504671606538262)) (node (lf 8929043885775664726162) (lf 15906709733) (lf 16913031292) (lf 891787497708224520))) (node (node (lf 13355901063) (lf 1564855) (lf 140753462165712) (lf 139650191573046)) (node (lf 14429905047) (lf 990906280989769868) (lf 2089087) (lf 1144026466813460556)) (node (lf 128105521160357) (lf 2056415) (lf 3473755) (lf 1130538757541249062)) (node (lf 9002857885867424759972) (lf 16577798375) (lf 112163272900684) (lf 8707800041680603316260)))) (node (node (node (lf 1138821) (lf 9076653869361651826838) (lf 9224444023324234301610) (lf 1376320)) (node (lf 42334217805837) (lf 118210990497927) (lf 1135041812513980628) (lf 139651667968076)) (node (lf 10478164998020038606860) (lf 14430150867) (lf 3211529) (lf 1130533257969762312)) (node (lf 1062944631225090188) (lf 8523620447) (lf 3449251) (lf 1130531063107223622))) (node (node (lf 4630618117) (lf 2056381) (lf 15906480301) (lf 11543511084)) (node (lf 95667109314694) (lf 44535120437257) (lf 1144050111280234678) (lf 94569274638364)) (node (lf 99517413499013) (lf 134155184283796) (lf 3195173) (lf 1130485979371716622)) (node (lf 1071961176664260750) (lf 1892515) (lf 1376419) (lf 140754334580840))) (node (node (lf 4764852231) (lf 8389107741) (lf 16040960233) (lf 116560312827956)) (node (lf 1252030384766599174) (lf 5302231115) (lf 1040507) (lf 954862088324022324)) (node (lf 127005875364007) (lf 6510272585) (lf 3195205) (lf 1130531059885998102)) (node (lf 64325255864341) (lf 15906676901) (lf 112163273637964) (lf 9076861010750892507148))) (node (node (lf 1188989884648439812) (lf 2089151) (lf 16443662515) (lf 14227767360)) (node (lf 12282159239) (lf 1062970472298815628) (lf 9445881521099734106334) (lf 9297969755648862617644)) (node (lf 1044928033423917192) (lf 1126021967398977738) (lf 3408225) (lf 1130517868027969592)) (node (lf 9002857885867424645268) (lf 16040911047) (lf 1376284) (lf 1153035864822644772)))) (node (node (node (lf 1204359) (lf 4362543159) (lf 13429720636300764741676) (lf 14228455508)) (node (lf 94567463469188) (lf 1646665) (lf 8523800663) (lf 16912449614)) (node (lf 303139) (lf 14430134419) (lf 3244301) (lf 140754333794312)) (node (lf 1433647) (lf 1827031) (lf 3391869) (lf 1130538759688732742))) (node (node (lf 11074084997) (lf 1466539) (lf 9298226494919463764140) (lf 109962840309806)) (node (lf 945853788350218387) (lf 5436416009) (lf 7986913385) (lf 138546787123228)) (node (lf 6641602578041397330052) (lf 7986667543) (lf 3309863) (lf 1130533258372415502)) (node (lf 20401471532) (lf 7315726437) (lf 13423108168) (lf 1108015258960576620))) (node (node (lf 9597689991) (lf 138551150149804) (lf 17248936145) (lf 139650057355316)) (node (lf 10256777044238822162438) (lf 1053954476615417994) (lf 2056427) (lf 954873083440300104)) (node (lf 8486322024707295297670) (lf 794697) (lf 3342661) (lf 1130538756467507222)) (node (lf 99517816152213) (lf 7047274567) (lf 900827139535339566) (lf 9076861015148939018260))) (node (node (lf 145140366778372) (lf 1630403) (lf 2007157) (lf 17046683712)) (node (lf 10134659209) (lf 44535523106831) (lf 9408965512754617893054) (lf 7822320302841473335342)) (node (lf 11611234443) (lf 6510321693) (lf 3162467) (lf 1130537659237564472)) (node (lf 65424767508503) (lf 15503777959) (lf 12214255644) (lf 1044943972181000260)))) (node (node (node (lf 7158066364012550996100) (lf 12416639145) (lf 139104127639757) (lf 95669054717996)) (node (lf 918828891447050372) (lf 40136939708425) (lf 140204310421719) (lf 138552693194836)) (node (lf 1400995) (lf 5704818709) (lf 3277077) (lf 137998105083916)) (node (lf 7449468967) (lf 876645) (lf 3539325) (lf 1130534362313244752))) (node (node (lf 738671712145571973) (lf 4362575925) (lf 17114718443) (lf 117659421818926)) (node (lf 10182981059645083369476) (lf 128106595147913) (lf 7986815033) (lf 94569274802220)) (node (lf 10846928735012479320070) (lf 135804116066455) (lf 3359035) (lf 1130533258775068692)) (node (lf 12148170899) (lf 7852630117) (lf 14228676692) (lf 1130538762373087342))) (node (node (lf 10134610055) (lf 8523358271) (lf 17248886993) (lf 116560447045686)) (node (lf 1499287) (lf 59928820162573) (lf 9445872513900345131196) (lf 112161460961356)) (node (lf 101716168335497) (lf 1810635) (lf 3293511) (lf 1130517866820010022)) (node (lf 134702591025317) (lf 7986798663) (lf 1144021519950659638) (lf 7674674287159932289060))) (node (node (lf 13490266249) (lf 97926090784102505085681668) (lf 7852433461) (lf 117661166649416)) (node (lf 12416376969) (lf 61028197523471) (lf 3187075) (lf 9298122900026426048596)) (node (lf 8633859947400709554314) (lf 8389369933) (lf 3342697) (lf 138002668585028)) (node (lf 101717107859607) (lf 15638257833) (lf 639004) (lf 9076861061328427384936))))) (node (node (node (node (lf 90119) (lf 9076653869361651925158) (lf 15906726091) (lf 17046683676)) (node (lf 13624270987) (lf 98531217785703672605851654) (lf 139104664461493) (lf 117661435084876)) (node (lf 101165137297544) (lf 14027432137) (lf 3547567) (lf 1130512367248523272)) (node (lf 130303739076749) (lf 16980353229) (lf 3482023) (lf 138005219033156))) (node (node (lf 4630585349) (lf 1564861) (lf 15906676909) (lf 11543363628)) (node (lf 1216014783430647814) (lf 57729259986953) (lf 140204310192311) (lf 16912449632)) (node (lf 99517413531813) (lf 1098999269653364884) (lf 3440925) (lf 1130534357749841932)) (node (lf 855780147877691534) (lf 1990885) (lf 3539327) (lf 1130534363923857512))) (node (node (lf 4764803079) (lf 8389107765) (lf 140203773485231) (lf 109963242962996)) (node (lf 14295670933) (lf 127556839325832) (lf 860217) (lf 98967321313332)) (node (lf 127005338443943) (lf 1108007568553853078) (lf 3506497) (lf 137998776172566)) (node (lf 1482805) (lf 16443580645) (lf 117660831105052) (lf 1044909887320522760))) (node (node (lf 13356032135) (lf 17114325175) (lf 140753327947984) (lf 13422362688)) (node (lf 12282159251) (lf 1062963875027697804) (lf 14093884496544902398014) (lf 963886879764824148)) (node (lf 128104447385737) (lf 1728715) (lf 3490139) (lf 140754334040102)) (node (lf 9002857885867424759956) (lf 15638257863) (lf 963886881576763476) (lf 8781587017975575740452)))) (node (node (node (lf 1204357) (lf 9076653868811560468630) (lf 1941613) (lf 13423149128)) (node (lf 9887797121270128132100) (lf 1035937878814244998) (lf 1135041812513980596) (lf 14227767374)) (node (lf 1237135) (lf 16309199059) (lf 3227913) (lf 1130534357481406472)) (node (lf 1062952877763674252) (lf 8523604055) (lf 3187075) (lf 1130533262130511942))) (node (node (lf 4630683653) (lf 1564851) (lf 139104127590605) (lf 139649520484396)) (node (lf 1204243) (lf 7047028805) (lf 1112522164304265398) (lf 100066832859164)) (node (lf 125906229502117) (lf 1761367) (lf 3309861) (lf 137998239301646)) (node (lf 1071961176664227982) (lf 1990851) (lf 11543273516) (lf 1130534364192292972))) (node (node (lf 2617434119) (lf 12685058221) (lf 17248936173) (lf 117659824472116)) (node (lf 1252047976952643590) (lf 15772262603) (lf 2072827) (lf 954863187835650102)) (node (lf 6715398561535624495238) (lf 794711) (lf 3227973) (lf 1130533258909286422)) (node (lf 93091568025198314593337364) (lf 16443547813) (lf 13087604814) (lf 7674584203072756809742))) (node (node (lf 1188989884648439812) (lf 1441187619047702584) (lf 16577880275) (lf 14362001472)) (node (lf 14429642887) (lf 44535523139655) (lf 9445881521099734106302) (lf 7379517380278345973806)) (node (lf 1044936279962468488) (lf 6510321749) (lf 3490145) (lf 1130531062167699512)) (node (lf 1499191) (lf 16040911015) (lf 11543085084) (lf 9076861023945032040484)))) (node (node (node (lf 1597575) (lf 4362543157) (lf 16980484331) (lf 14362673238)) (node (lf 112159649513604) (lf 44535120453701) (lf 8523800631) (lf 17046683726)) (node (lf 319523) (lf 1744981) (lf 3162383) (lf 1130484879725854732)) (node (lf 3154468903) (lf 2089183) (lf 3416479) (lf 140754334302278))) (node (node (lf 10000375941) (lf 2056371) (lf 1957999) (lf 112161863598126)) (node (lf 1220629) (lf 7047028745) (lf 974965) (lf 954875276826345500)) (node (lf 8412526040113757855906) (lf 65426780905495) (lf 3326247) (lf 137998641954836)) (node (lf 20401618988) (lf 7852597349) (lf 13423370312) (lf 1130538762238869612))) (node (node (lf 10134560903) (lf 1564735) (lf 17248919785) (lf 109963377180726)) (node (lf 1237139) (lf 1679437) (lf 14020088513050675216444) (lf 963880282695057480)) (node (lf 101716168335525) (lf 104576584825608356753915930) (lf 3162439) (lf 1130504672680280102)) (node (lf 134702322573461) (lf 7047274535) (lf 963877534721294388) (lf 7674584207470803320854))) (node (node (lf 13490004103) (lf 1663171) (lf 68727329415253) (lf 112163608428616)) (node (lf 12416376981) (lf 61028331806735) (lf 17249067261) (lf 1135006070465888308)) (node (lf 15772000427) (lf 6241820749) (lf 3178857) (lf 1130538758749208632)) (node (lf 30239992635415) (lf 1908841) (lf 524316) (lf 1108015258624950340)))) (node (node (node (lf 1089541) (lf 12416622761) (lf 139104127639725) (lf 98967589650476)) (node (lf 112161729912964) (lf 5436416071) (lf 140204310421687) (lf 139652204838996)) (node (lf 1466531) (lf 64327672045589) (lf 3162391) (lf 1130512367516958732)) (node (lf 7449468943) (lf 843843) (lf 3359103) (lf 1130537660848177232))) (node (node (lf 1105927) (lf 4362575917) (lf 16040943791) (lf 11677728814)) (node (lf 12147925139) (lf 128107132035209) (lf 974905) (lf 900814494748966956)) (node (lf 10847144912193109418018) (lf 1108007568553951430) (lf 3506491) (lf 1130534358286712852)) (node (lf 16308936883) (lf 7315693637) (lf 14362894422) (lf 1130538762775740532))) (node (node (lf 11208351879) (lf 8523341879) (lf 140753462198504) (lf 117659958689846)) (node (lf 1761431) (lf 59928551661581) (lf 9445872513900345000124) (lf 954875282463555660)) (node (lf 128105521160359) (lf 2056413) (lf 3342663) (lf 1130531060959739942)) (node (lf 134702591025301) (lf 7986798631) (lf 918844288233209928) (lf 936838887815807012))) (node (node (lf 900812293645844612) (lf 97926681079912863791333380) (lf 68727329169461) (lf 13422559304)) (node (lf 1220745) (lf 100948774286038799349235726) (lf 3195139) (lf 1130484879457419272)) (node (lf 1417261) (lf 6241755165) (lf 3244397) (lf 138004279394372)) (node (lf 135802102669479) (lf 15638241481) (lf 14227767324) (lf 9076870070726705397868))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9076653869361651925142) (lf 16040943819) (lf 11544100908)) (node (lf 909820592747806859) (lf 98531217821732469624815622) (lf 139104664330421) (lf 13690994764)) (node (lf 237595) (lf 14027423944) (lf 3383707) (lf 1130517864806744072)) (node (lf 846771849111306380) (lf 138553297895628) (lf 3252619) (lf 17181925444))) (node (node (lf 1409392645) (lf 1548467) (lf 16980484301) (lf 116559775957036)) (node (lf 11745222795) (lf 5436416069) (lf 1144050111280365782) (lf 17046683744)) (node (lf 125905692598437) (lf 134154714497172) (lf 3490077) (lf 1130537656284774412)) (node (lf 1071961176664260774) (lf 1990887) (lf 1335324) (lf 1130537662458789992))) (node (node (lf 1543626759) (lf 4094009373) (lf 140203773452463) (lf 112162266251316)) (node (lf 117110136283269) (lf 1044949476249747592) (lf 1693418338862825528) (lf 900818892795478068)) (node (lf 127005875314855) (lf 9076798001593970114710) (lf 3522881) (lf 1130512368188047382)) (node (lf 64324987412501) (lf 15638241445) (lf 109962437656611) (lf 8560181037701221892104))) (node (node (lf 1122313) (lf 1564847) (lf 7986913395) (lf 13690830912)) (node (lf 14429642899) (lf 8707854109071898132620) (lf 14093884496544365527102) (lf 1144052855092527228)) (node (lf 128105521160329) (lf 2056403) (lf 3318163) (lf 138001057873976)) (node (lf 9002839869819446395028) (lf 15638257831) (lf 1135024766928781398) (lf 9002947946860493013028)))) (node (node (node (lf 1597573) (lf 1515577) (lf 68726792478797) (lf 13691584588)) (node (lf 112711552835723) (lf 8486466154191170060422) (lf 1103514964915290292) (lf 14362001486)) (node (lf 1564815) (lf 14295916691) (lf 3293449) (lf 1130537656016338952)) (node (lf 8707709974640019669132) (lf 8523604047) (lf 3219847) (lf 1130534361642156102))) (node (node (lf 4630814725) (lf 1564843) (lf 139104127590573) (lf 98967723868206)) (node (lf 1543675923) (lf 4899512329) (lf 1144050110474928310) (lf 11274813468)) (node (lf 125905692565637) (lf 7986667591) (lf 3162407) (lf 1130512367651176462)) (node (lf 8781505959233624260750) (lf 8929278100447367282850) (lf 12214362166) (lf 1130537662727225452))) (node (node (lf 4764917767) (lf 16980091061) (lf 17248936169) (lf 12080382004)) (node (lf 10256777044238822162438) (lf 13758980235) (lf 2089211) (lf 918844286421270600)) (node (lf 8486285992611741450374) (lf 712777) (lf 3260741) (lf 1130534358420930582)) (node (lf 101716973740197) (lf 1892455) (lf 116561320149076) (lf 9076861011850404134926))) (node (node (lf 1188989884648439812) (lf 565315) (lf 16577880243) (lf 786496)) (node (lf 14429905047) (lf 52232238784583) (lf 9445881521099733975230) (lf 7896026214343152943150)) (node (lf 1044936279962452104) (lf 6510321741) (lf 3514795) (lf 1130533261190987832)) (node (lf 31339772698647) (lf 16577781959) (lf 11677319196) (lf 9076861025044543668262)))) (node (node (node (lf 1204363) (lf 101717107974313) (lf 15906726093) (lf 1376352)) (node (lf 918828891447050372) (lf 4899528773) (lf 65428660084791) (lf 117661971955796)) (node (lf 1351843) (lf 64327135158293) (lf 3211535) (lf 1130494775330652172)) (node (lf 7449468971) (lf 1585320401457348688) (lf 3441021) (lf 1130531063778312272))) (node (node (lf 11074117765) (lf 2056363) (lf 69826438094895) (lf 11677581358)) (node (lf 46732801187861) (lf 128107132035271) (lf 7986913337) (lf 1135019264605519900)) (node (lf 8412490009117514285188) (lf 135804116164807) (lf 3244337) (lf 1130517865612050452)) (node (lf 3691421747) (lf 7047258181) (lf 13691805772) (lf 140754334613612))) (node (node (lf 11208302727) (lf 4362592311) (lf 15906709713) (lf 112162400469046)) (node (lf 12282159251) (lf 59928820162629) (lf 14020088513050138345532) (lf 1135017068535447624)) (node (lf 92919941079177) (lf 1827037) (lf 3211591) (lf 137999849914406)) (node (lf 103916265447589) (lf 7449927751) (lf 900827140072210486) (lf 9076861016248450646038))) (node (node (lf 11342520453) (lf 1728707) (lf 8389566549) (lf 13422411848)) (node (lf 1237129) (lf 61028197556295) (lf 17249059068) (lf 7896107283534492270646)) (node (lf 11745452171) (lf 8389369941) (lf 3211625) (lf 140754334187576)) (node (lf 34638307581975) (lf 1621353597059760200) (lf 13422362652) (lf 9076861042636729712710)))) (node (node (node (lf 872488965) (lf 101717040857256) (lf 130307900154029) (lf 100067101294636)) (node (lf 1171471) (lf 44535120453641) (lf 135805995245751) (lf 14362083414)) (node (lf 1351717) (lf 64327135043605) (lf 3277079) (lf 1130517865075179532)) (node (lf 61026049777679) (lf 106994141370981130044981282) (lf 3383707) (lf 1130538760359821392))) (node (node (lf 1006706695) (lf 4362575901) (lf 17114718439) (lf 138550143057966)) (node (lf 14295408787) (lf 127557309112518) (lf 958569) (lf 900815594260594734)) (node (lf 10847144907794593103878) (lf 999917328870719638) (lf 3350935) (lf 1130537656821645332)) (node (lf 12282388627) (lf 7852564549) (lf 1335392) (lf 140754334695542))) (node (node (lf 13355835527) (lf 8523341871) (lf 130857723298000) (lf 12214599734)) (node (lf 12282159239) (lf 100344827939109294114947084) (lf 9445872513899808129212) (lf 963882481718313036)) (node (lf 128104447402121) (lf 1827027) (lf 3457357) (lf 1130533259983028262)) (node (lf 134702322458773) (lf 6912794663) (lf 963880284506996808) (lf 7674737337554715590692))) (node (node (lf 1006739467) (lf 97926681115941660810297348) (lf 139104664576213) (lf 139651399532616)) (node (lf 1515669) (lf 1712209) (lf 3293443) (lf 1130494775062216712)) (node (lf 59926403964941) (lf 8389369885) (lf 3309933) (lf 138004547862596)) (node (lf 135802102669463) (lf 15638012073) (lf 14362001436) (lf 9076897092324469669996))))) (node (node (node (node (lf 1106053) (lf 9076626847213796245654) (lf 16040943787) (lf 11678318638)) (node (lf 1155085) (lf 127008023060679) (lf 134705544077493) (lf 138552156323916)) (node (lf 10478164998020038606868) (lf 5839167571) (lf 3178761) (lf 1130531058946473992)) (node (lf 1062952877763674276) (lf 6510338127) (lf 3424633) (lf 1130517868967493702))) (node (node (lf 2483134469) (lf 1548459) (lf 16980484269) (lf 117659287601196)) (node (lf 11745222791) (lf 57729796874309) (lf 1144050111280365750) (lf 139654889193596)) (node (lf 99517145063557) (lf 1098999269653364884) (lf 3178789) (lf 140754333827084)) (node (lf 1071952929991475342) (lf 1892547) (lf 1597468) (lf 1130538761970434152))) (node (node (lf 2617368583) (lf 8389107757) (lf 1144045712696983726) (lf 12080234548)) (node (lf 1237015) (lf 127557309112456) (lf 1024123) (lf 918833291304992820)) (node (lf 100617059360903) (lf 712789) (lf 3178821) (lf 1130517865746268182)) (node (lf 31339638464533) (lf 16443613413) (lf 109964250382408) (lf 9076861008551869251592))) (node (node (lf 145136138895364) (lf 17114325167) (lf 16577896691) (lf 639040)) (node (lf 118209782145171) (lf 1062970472097464460) (lf 141304358953199) (lf 810742495222071340)) (node (lf 828755251310133384) (lf 2056395) (lf 3375457) (lf 1130512370469748792)) (node (lf 9002857884217955877012) (lf 16577847527) (lf 1144031966183538774) (lf 9076734923155465437220)))) (node (node (node (lf 1138823) (lf 35737953558581) (lf 68726792233005) (lf 1376334)) (node (lf 112711552835717) (lf 1035945575395639430) (lf 2023543) (lf 786510)) (node (lf 122058542596238) (lf 16309215443) (lf 3326217) (lf 1130538755527983112)) (node (lf 1062952877763625100) (lf 17114587351) (lf 3375485) (lf 1130537660177088582))) (node (node (lf 9463472261) (lf 2056383) (lf 139104127393965) (lf 11677466670)) (node (lf 10134659219) (lf 57729259970569) (lf 9372058511608756486326) (lf 1135001672419213340)) (node (lf 125906229436549) (lf 5839052823) (lf 3260711) (lf 1130531059349127182)) (node (lf 4362461229) (lf 1876069) (lf 1597504) (lf 1108015258624950299))) (node (node (lf 4765048839) (lf 16980091053) (lf 16040927441) (lf 138550545711156)) (node (lf 1252047979033059334) (lf 15772246155) (lf 2056435) (lf 109962437705800)) (node (lf 8486322021408760414342) (lf 794709) (lf 3293509) (lf 1130537656955863062)) (node (lf 134702591025331) (lf 7449944167) (lf 138551552704636) (lf 7674584206371291693076))) (node (node (lf 145140366778374) (lf 581699) (lf 9224480056519836713138) (lf 16912449600)) (node (lf 1237141) (lf 61028331806791) (lf 9445881521099197104318) (lf 819750796135940142)) (node (lf 11745468587) (lf 8389402717) (lf 3539297) (lf 1130534360702631992)) (node (lf 65424767508519) (lf 16577781927) (lf 12080021532) (lf 9076861034940148318264)))) (node (node (node (lf 1597579) (lf 12416639157) (lf 15906726061) (lf 16912810108)) (node (lf 112161729912970) (lf 57729259987013) (lf 69826975031351) (lf 14227865684)) (node (lf 1368227) (lf 7852433477) (lf 3195157) (lf 1130504670935449612)) (node (lf 3154436111) (lf 843877) (lf 3506557) (lf 1130533262801600592))) (node (node (lf 11074183301) (lf 1126004373065187498) (lf 13503584176538450182190) (lf 116559910174766)) (node (lf 10182836931262867980292) (lf 114912455614601) (lf 974953) (lf 819749701456150572)) (node (lf 8412526037914533249156) (lf 135804653068487) (lf 3424565) (lf 1130531059751780372)) (node (lf 12282405043) (lf 7047258149) (lf 1597518) (lf 1130537662861443182))) (node (node (lf 13355786375) (lf 4362592303) (lf 17248919761) (lf 12214452278)) (node (lf 14429642899) (lf 44535388872717) (lf 9445872513900345131228) (lf 1144024267790205000)) (node (lf 128104447402149) (lf 1810643) (lf 3260743) (lf 1130512369261789222)) (node (lf 101716973625493) (lf 7449927719) (lf 963877534855512118) (lf 7674593222366639472676))) (node (node (lf 13490004101) (lf 97926681115943860034904130) (lf 8389566517) (lf 116561655005256)) (node (lf 1515671) (lf 61029271330887) (lf 3162371) (lf 918844280381472840)) (node (lf 15772016811) (lf 6241820701) (lf 3309929) (lf 138001997414468)) (node (lf 65424633159703) (lf 15638257865) (lf 13690830876) (lf 9076861048134287851600)))) (node (node (node (lf 1409359877) (lf 516147) (lf 16980484325) (lf 11543248940)) (node (lf 1215997189164187654) (lf 7047028807) (lf 140204310323415) (lf 138552827412566)) (node (lf 10773132750418740527108) (lf 134155184283858) (lf 3375389) (lf 1130531059214909452)) (node (lf 131403384971407) (lf 1892581) (lf 3408255) (lf 140754334384208))) (node (node (lf 1543577607) (lf 8389140541) (lf 16040911023) (lf 100067638165556)) (node (lf 12147925125) (lf 114362699792520) (lf 7852597305) (lf 1135002774884286510)) (node (lf 10847144912192639614982) (lf 1108007568553951382) (lf 3375425) (lf 1130494776001740822)) (node (lf 16308953267) (lf 6778560549) (lf 1597536) (lf 7674584199774221926408))) (node (node (lf 11208417415) (lf 12819292335) (lf 140753462198480) (lf 138550679928886)) (node (lf 14429642887) (lf 1062970472298815690) (lf 9335178535360133824700) (lf 1135019267558703180)) (node (lf 101716168319113) (lf 1827019) (lf 3359055) (lf 1130537658029604902)) (node (lf 6936804533563976614036) (lf 16040927463) (lf 1144024269602144328) (lf 8560226089090658467876))) (node (node (lf 9597722763) (lf 1630279) (lf 139104664576181) (lf 13690847308)) (node (lf 12416360585) (lf 53331750412365) (lf 3449251) (lf 1130504670667014152)) (node (lf 3020201997) (lf 14832804045) (lf 3285391) (lf 138004682096708)) (node (lf 135801968320663) (lf 1049465172316979368) (lf 786460) (lf 1153056760375722092))))))
set_option maxRecDepth 524288 in
private def p15328 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xec3e987bf0fba0f74137832f050a154c2c5850710f113ee00f806c80d30ca401d805f0fba1f4c3df832f1166007c05684fb00d10ca63ee832900aa014c01d87d707ba1f643e9826f113514561ea82f9050513ee283858b0a36032a194c7d90fba229c3df414f83da22ba067c0cf0f7e1f7c0a7827107c60ae41454325822e1ba20edc32506ae0ca2038c04f00e1053e3ef80cf0f7e04040a7409f809e044c137807d032e20bc27d858d0a2a027a0a7c1db118a1f643ee826f009a053c45e489b83da0cbc44f8284829f1f74461804d04de045c1f2814f0fb607ac44d48c3809a1f64137815d117b1f5c08983dd03da230c09f489b865e22f444d48c581ea1f4a461c5330a7a156c460c32f050922fe1d184a4917b00ac18c80ad04fa033445dc5471173162c28d48b583da04fa038c8a110fa044c038441188021042455c0ad019920260198808913f22bc43ec89f0ab10cd619a836890f303f4036801f0f9d213e0c880a8819f1f7c0ed80ce8b0f161c03747e1808622820edc1db0fc20eec3ed4549822e053a256c34307b71614034439b82260104038c3db10f101be037800100e1076e22987e8819f1f7c43e80cf0fae010442787d900de14242c6854907361f6c136802304fa0c640ed87cf0fce07dc07987d283b709b40ed439b8082044c284850d0b1a15942a48531027e0e6c1ed87e70fb6076e011827d06860c6425687e503b61f3a427c04100de14242c685490a1a1594298804109761fa43f3884f03d607b445a83390fa5213e089813f07ae22aa067c3e3022e033c3ec884f02b61f4c0a7803f03d607ec03787e70a0e0cc42c5851b019a02b4459c0fd0f9d033e08b80cf11661ba245bc177046d22d61f184ab08ce1f6c45887e491670f8c1fe88448b0b16142a448b180460d0a256c02304fa0d0c18987e5078612b2067c1eb09761f9c0ff87d3007e01bc283858b0a360f8c41e832b019d21f643e87de915f044c1ee813e914b044c0f6813f114a14b243ec7dd0086229c3ec88af0fae045c1f2815b029e07ec43e48af8fba0f74089804300de14342b28531027a0664456c7e3089a1fa2454c1970279229e021826f0976130403787e90fce1f94287850d07c2119c29e85650ab614c445387d7115207fc3e9832f050a0f54455c44d0fc522a613784ab110a0cac3f183d50509229e137811307ba04fc14281eb065612aa43ec7e710fa2282452c58b0a0e01ba451c559113e04f2450c26f07b20cb4142489f8aca14c21aec19902790d0e13683bd062e09f21a0c34106ba0d0a421c06310852276184833e913703ec3e74899863209f244bc033110122560fb857e8aaf09bc14280cb044a155a199c3d906660a12449c57700da08ae2b2850c84130fb402b828c840f081c1158208812b00bc04a482f808a01f4002457f822615fa379c113027a21c4036457f87a6012c09f451d822602b40f6813f019a14bc112c57f0a3907a602e828a83cb07a411281e48dd3018c41746e781b60e4419f42478dd21bcc12386e68dd308fc11c823b0dd1224603f809082a309841328150911f097c100488d8a7a15e2445c4671109025603f80949113133426584f4895b119c24644a989520e942564887815205c403f818c910b0f9c27384a68127061c0c781710125220e25384a503fe0cf2440c07f01250c2e185846e90ff04640b8801890fb161c037487b808621a243cc1ef027d21de1ee828384de0a0a43ac26f009e0a12439c11707d60eb2438c5030a0d21be437864f08ea1922437c47708f21a622c2c58d0a1114d62c2853490db0fd409e886b8a0615ca434c26f050601ac2c3c5530b16141a293c4750e7911ae1d684cf08d60da227bc0050a4e162c27b44ff89fe161a13dc26d04f5219e2c5855282430444090486584da0ed4153827a90c7121426d486181b6217e1c8810e81370e4c13484ee812f025c004809a90bb0dfc170485b899a0e3c25184ec8903120423e83ac90b3091c20784d490af15ac2b6854289bb0e0c26e48518996136c26e8467078e0eb2030c06110a121561ca84e510a7166c2b3485184e20ce41f6828e909f045c0fc815b029d13ae13184ea89e31334278484d86120da228bc58d0a2d153e2b2854e8a531634294484b88ce12aa424c2b5108f0f8c422c2710515210e13883f1051521061f7814e907f045c0a840c1817a030400c455f86fe0c82282c38706e20bec282855e907b09c4147483b87e20a3a41cc11707e20542288c5850a2120de2ce855e8a3315fc28c457b8b0a15ea41ac467091120ce26584dc906316342a4482f87e2053a2c4c5210ad114162828567072914de2a785650a55148e29b85890a4513ae26684ea905b15242c68574905711dc12184d2905314dc2c48594904f05bc0d24825873e129a411c5010b2d2086043840b1035207e2cd858e902f090440b481d8232046c11b481b82de062a40cc4cb049e10bc26f4545898e151240bc4c706fa11dc26948158ae209aa2c9c5410a43164c290481384e609d41b44811811e04a40c6480f836e20360b7824b046d202e082837d020d15c62c885408a8b0df426945038b1614b227cc5030a890e7627c8571073920260578018900f0c2419145918b2616422cdc59d0b3520161ce85730b1615c2292c59b0b3a14fa280c5010a49200e0828371047a041a400c2cb05bd) (q (ReplayFast.packedGroup 6 0x130c3fc87ff02ba1fb402581ed004a14bc29882250ab211343fd83d7013e11643fb80cd108a1fd2066c32f05360a1204fc3a707520f8c00c87f501560cbc0664025909e04e2002c0050f9a00943f9811100a200a404f82a502fe1fac29bc15f02c613de27b87ee854b040407d87ef0fa20c6415287eb02c613de26187f8854b0efc090853704f90446028808700f600c43f987eb031205fc35d809f854a0aac14a87f711061fe2012c08700f200943fa82b70fe61fdc17182d70c1900963ea807904fe0cbc1a08612800b00143ea80fb0fa202b401280fb0fa20ba4039807900ee01f402287b302221fac26187f90572047c3fa809f0fd9047e1f283c50a92053409b8579026900164428101004a1f54056807d008a1fbc08887eb0062001403d805700aa1fd443c87ec800b1fbc3ea815502c61fb410387f903da0f4c0024111804a021c08e811102fe071c0c485ab09ee047a098c0310261221607d87d0910721243fa487987ba040407a80fb0fde1f5441587d090ef00b41db83f50aea20c4294827b02420b4c0bd809485170f4c3e985750ae620c4281855d0fa203fc07887ef05161f52436c10110d7130c3f742e982021fba171c2e306b20ba23e5c3dd009e066417787ca84f300ac13c486587ba013c2818863909e04f242dc1a107d620fa379c1a10de51f863f087ce90b30984102432d809a0cb2185c1b703bd06fe1f7814c814706fc18540a182ee0eb2001c0a300060282420c2d510c909e618c82788f7f0fa441e428b80960a2a023c0470f7d1f3e01487ce907704fc43e828490730f841ff482b865e147240cc15d00aa01ea407c6470426199a3f4c32106c60b823f3c4ab094a09843f2c393021d16b61668084800b044c2d6813f000a14c23f1c2d704f51f8641687d28fbf1f4c1da802b0aea20c413e47dd87a20a0a3ecc04711351f5e1e9813c8fa70ed41fa47cf85ae21923e5c7cb0ac51efe3df83dd032e1f2e2ad853302791bce1f5814c851b0f8c146458387de220a2abc04d0aad160602086f28a5b0f4c296456d87620fd2067c3d5019d154e0208552866709bc199414f809e053a2b5c4c710b115962658862820f0414083411f8222047a084c105021109de136827684f309b413c4139822604e2142c26f050904f6089813c8277044c09d44e38992138a2b0c4c71055134e26384d2850309bc14044d5898e1352272c4c909c9157615585808a7b15b42b5450f8a7a143a002c565000915662b2855889fb160c2ae43538ac20d4a002c4fd00091efe1ee804f05e20a0a28ac0490a291ba602788ae841309c410446d385421f820f4c27103d1054608b81508617133c1854563809e21da26ec4cb09b911be267846e82f304640bc44e9899a13a2276c4cd09d913be26684ee829b045c0a642d184e60b4209bc115026d04ce08a8132826b045409a414b822e052a204c4d10811136e26584da89b3132c26c44d78996135a146c2710519070608d81c08263045409844df8996137a2a2c2490a89138602f84e08a77098c42d409b899a026a0c7c383103106260c48227031d08861a982210a76158a1ccc2ab0731162e02b88448b0300ac1cc457f87d221122bcc25f101d14ee2b6853a8a6714f4299452d82260664436450d90d60fd201dc7d9020200ea270c11703fe210221bc2c710890e6613683b511310ce6011806c865b09bc460427d84da09f209fc113027d0a2e08983d3116907f61268236819f044c28a819d114500ee3df803b019e0cac0fe87dd0fb20a2c19687d30672162a196c03b065607f43ee86e90fae229c159887900760f4c089850d0aca14c42bf813d112a07ac0cc87e70fc612f43f2888b0fd10a2e3ec87bf019e00ec1f9816900760acc037803b0b160cac0fe87dd00c600ec159850f0a7a0a2c41c81910b0215e41f8803b097a1f943f48467110a129c3f184e1079e10dc1cc83f485171b4c01d41fd80760acc13783d100860a2c14240cf8f7e07f43ec832d019d0a3e08b889e819f229c01d82b30dd21f5c14780cf0a590a3e01d83d304e21f2c454828e8dd300ec08b86e90da707ec2c5c4b70fcd0cb60fe827100760fcc0b48063107507f601d87bf05660fcc3ee82c507a2010c3ec87df0fae05a408986d3065e0cb43e987e703fa22b43e7801f00da143c286853d0aca15e4298813d03321f8c1f3858a8fbf010c01d83d1056622b43e7801f00da0a2c28788a10a7a1f9c2bc87de915b010c01d83d104de0acc079828b11821f4a3ecc03b09861f62454c3f107d21f5c3f1835d82260d723e5c03b00c601743eb889b0f95229e02088a7022e1f5a453c041007e1f5c3e9889f83f21ba244dc3d30aa522361da83cf07e91f7e1f781fb0b17212c1fa83b30fc90cde446850e851700ec1518586819f162c283806e80771f7c06783e304e200ec148833705161efa3edc87100cd0cde01d82ad0fb50cd619b833490ab0f8c417c271105d1476025851c8517015c145482f85220a2a2cec38910a9144e2c585128a7306041dd82db0821033e3ee803b052a1f6a034c59d0a72088201dc7df019e01a402e87cb00ae1efc03187d7007601bc28685650a62154c1eb88ac8653044c0cb806f10e204e2034c0cf0fbe0ca408080688b1b02b418c802b017101a63ef8069019d154e08988a88a37119c2524069865203dc03487d70652) (ReplayFast.packedGroup 6 0x22e441e832b09861fbc07b87d5015a032a033c7f901fa21aa019c0050f8e033400287c70ff20a8c1e880270a0e219c196817902161f52013c00500da1f1a010c0050f8e00843fa804300ce1fe2010c11d004e05e4001800500ba00843e4807f02d2068405440218ff2000c1f4817900ba20bc00287c70042047401381b102da05a4295885b045607e4035803f0fa9009e15280050f8e000c0bc825f0fda010405b87eb004201ac284852900661f2401383bf0fe500ce019817902b6017403f80a880670a9400287c7000605e412f87ed008202dc3f5802100d6141c28185090a5220c40c8813d072e009c09087c90fe605ec03f828104f61f4416980330131056e3fa800302b605e405b87eb0006097c3f680050f8e0104033411f80ba15fa05bc003000a1f1c05b811f052215fc3fa82a3053a08943fc411f823e1f440bf87fd000a1f1c001817904be1fb402080050f8e1fcc01184ac823f000c3f9815b000a1f1c001817904be1fb4020801f09f616141cc40c980820f6a05cc32b03d620ea05bc0050f8e05e402e87f5016e1fe4151800304be1fb41ee80590faa032403740b7800605e412f87ed00ba1fd41ee80590faa00143e3804107be0f1405b87ef07fe0a4445240b7800e0f1409a817b02f201643ea81370386000c1ef825f0fda01743fa83dd000a1f1c02087af0f620b2c0ee81d90fa21ff405683ff089e0a443fb806d023e1424283850b05da0bac28b85030a6a02e405b86e9027a06cc18d8315047a07cc0fa81930441097e02d86f282f3097c07e87ef054a00143e387cd007a05e43f682b10faa07b419442b181de097a152c7f3000a0ab43e3428f8a1e01ba140c01f055a009212fc7d102a21fe40bc87ed000a1f1c00f87cd007a1f6c3ec4225889e1fda0a8c1510005077601b82b882ff00dc1e581dd026d05e600287c70f9a00f40bf817883630edc013417f800a1f1c3f982af004601ac11585770fa60f443fa87ff07e6000c2288005058e018c00183eb108905e6001815b8ff2054622687fe823f00143e3829d059601ac2838867065e0a02033c3d1054600841db80668193141c433832c813f101c0bc4003823e08ac2bb80c90ff6000c3fc83cf013d05360a9828e823f0324002806f0f8d032600287c700060acc3fc40c78aee08ac03740af876a019e44983f4800700143e380670fea0a843f987fb00ce1fd41ea80050f8e010c00187af0f62008c43d806b05ea0bdc17785090a0e20c4294850310ce22e417482850fda02bc3f583bf004e09f413d8373060e0b7427e8352815f016c1f280050f8e010c3d9811f02ae00dc2a487d103d6042c3ea80ad0191019e00187fb000a1f1c3d9805d044a1fdc0338001007e01043ea87ed056201bc28488310fe602bc3f5811f006a00dc3e4817f0fa102be11287f7000a1f1c158811700ba09c415280c70f921f4403f880880cf000c02e88550ff600143e380af0fa2007c03385070a060ba43f685091062000c11287f700ba1ecc3f9817f0f92031c3f58035023d031e00287c7003e0efc01240af800608943fb80050f8e097c06687fb000608943fb805d04e200143e3806b0a12141c28588310a0614d417487ed022e05343e4807f0066031c00c80af0fa905360a680370fd60a943f9414d8f661fcc15287eb023f055c08f40c7818e1fec17487ed022e000c02e83e304e201fc01981b1107e053400c81bd02b6054410242e987ae0d720d8c033000606440d8817b1121000e00187cc859700143e3801b0042007c3f587d1057305841e2819b83ae04da001c0050f8e000c066c0230fe5000e00287c70ff600f4165850710ce033400187f4819b033428a40038ff6066c00287c7007a0b2c28382b90a26000a15cc7fb05e60ae415a87f68597001403387c6857300143e3803d0ff60be43fa884700c6019c3f6850707ae140c2a9422587c60892152c3bf0fc50a3606181e285170b2c2044279836e081212fc0050f8e0aa43f9417f800a1f1c00e817f0fe9089615a81e882ff21243fb82d704f105961f8814c803b0f54021801d05de21a20aec05100fe2192013c02702fe048209fc04b03da04fa0acc3cb026d053e1aa833e8223092c40d40d78186201a022c0d7016100b61e28134804b0c6413e400581ea1f5400287c9005e00943e68045005a1fd402b886d0ff20ae440c828d00f61fb41958165032e1fbc0f681390a5e08944558884805b1f5401287cd000a1f24017827f068200b408887ed00aa206403d87f902b221aa088c04507ba04442ad8533029e0ba2088c32f050a033614a87f2805b0a443ea832f0f9a011401687f907a20a142aa88310fe61574442402d8faa0cbc3e682bb0fee0bc43464025800a1f2401787d500a2009403d8291005a1fb402580cd0fea0cbc1ee82850ab614cc0a787ef01fe1f440568556819b0a4415c87f305161fe2016c051000a1f24017802500fe045c01687f504e20fc41928019029a097c0de8101040900b602880250de61fec00287c9005e01ec14887d50f66013419783d5050a15542ac88310aee027c3fc811f0fe61fac1df802d04f60b4c440409f8fa61fca012c0050f921f54012809f0fda05640ae84f6813f0a4429b87eb013e1fd415c87f30ff20f4c43b409f809601fc028832f07ba0a142ad853310c5009600287c905d20144017807f0faa))) (q (ReplayFast.packedGroup 6 0x182601887e08b1307542c446078216040a0f3c231044e079a08ec24b02560f0c0c3811d046203f40f3460581b60cf21d5c3ab0c11142e29e839489570d3c1a88676874b0e941cf848880b30164028810288f3142c11f88148757181c0d78604874f0eac1d384aa87530924290859106ea0ea4043889e839711e40e5448b8796122a236c009105d070623681c091430e0418f41b5836a072a235c3ed08d510be127842e903b093c11b4483828208640f041cb8482072c43442d181060b4220dc269099a207420d88328023005400880a88837106c241489f8816062244dc4a3113922660478184909b0964426489384722212448c869104607ca0e5c0b50395222e054810e9017163c28f8241101607142a2488584b2220e109826a836314fc2cd81b090f70e4444e417d82fa01a243cc0d909f921de23384a68ff7098c3fd487187c60eb2417c0070151148e130882e833f0924291409f833e027a436c0fb058d21ae18182e290d309041bb80b5020d219612a826a90c709241be85210b220dd441084d490b7148408345238a42164440581c90a89072e29181ca8aff13cc3f54443888615fa3f7c21b0fdd216612684850702137a423c0fb108d2156062855e85cf0dfc1738363064d211e423803103bd214e1e283c303c92146184855e909f04bc0f2484d8b46139208cc119022e0692423c1df107e04d20a1c143034d152626888b681d30c241bf831e81c703a4071801880bf152402f81a28fdf06dc3f745ab899e16aa2a4c1a903460fac2a4484586fe213204fc081013d20962338825091120fe0ef83cb03c515460db855090770e0c21284de8feb02fc3fa480781da201a2b8c5710a8908160db8204905f0e44076810e90530fbc253481f8a02168220ac439082920661aa8320901b0d941ad83208993109c26441478b2609aa06ec0dd028d120e265850d01360e4c1f387f6885b092c241842d09b12026124880a900f06dc100458b80a6162a3ffc0870ffd1f96124837d0fc920061f084a68fff14041ba47af84ca2032294c4230a5111161328441088a1eba102c0ed04090b661bc82d909a91ff611f84d28ff7128c2784415882a0a2a299c24b0a66077a3fcc12303111fde40988508feb049c0f2444584ce11140d283ef0b091fce24281da8fdf05040f044dd884a1372099c38d0265168e2ad85a281bf037c14483408fdb030c0dc80d28f6703d427e411b82361eca3f5c44101351f9626a882306e91f8e2688173046d1f86028807a8fb70fcc0b540d381a602c23ebc1b910191f461be82490fa2041a237c0a708dd1f5609480bf03c91f4641185448f9b04a444047c9863a1f7a3e3c231044e0282237c0a5003106ee0dd846e8f6706e400c47b186fe14dc18f407f810601fc170457d894215f23d7c1a50f5e06a2050c81d014208da3d7c05b0a911bce07b84fc8b5706ec11b43a387460e7c255459d846e20740b983ac8b17014427e4589839a08da2c2c39304d213c22bfc445075906360e6818c8afb126c1d6456b82e60a2a2b2c2551029156e27c826a8aaf11c40ed455388820ff422e455184c208da2a7c173081114ae1fe852a8a6f0d8c16f4535836e03641024533846206320e8c1d1031914be0db88588a5701e4091816c8a53092c09584c982de061a21dc43b087e0eb21a9c4c90b390a5e14b83528a130f4c2b642f9847e0be21bdc04100d90a9e15387e08327092c0c940258056009218dc24506350dd61248508805f015c0174021809e00820f9c37503e50cce15688b0809b0134199403382c600ca18dc37b0635145e1bd826b0b260c6a289c143087e209a287c85309c514361c9826909d9078606c82610401056e0d281a900fe056a08ec24b023a0782285c23f019914261be8108885f10bc26e44fd84d21f921a9c02306a513ee02087d6805f0adc01744f78a1a04f2067c04f019d1236020852c88430ed4203c3d307e90ffe063888c87b70b4c1da827a877f00d41e48183026900be017807a876f0df412484d482cb018c0b243a986fa135200ec29d00390e661e887d2871701ac43882e8815f008c057437380860a12045c33f107901f603e808a851f0a3c2a8435d8afa153c13d435387a202ba194c381049a159218dc08902110c56061821b02050c3620a842107590c1e13a827106790be61b7881509a903ae18182c681cb0394075801885ef0c0c212838306120ac418f880109010bd6184832085db09cc16f42eb883e104c1d642dd88fe120c1d642cb858e0afc1f1883c815b096c05642b98b120e52158c3f7050e0af2152c36306be0cfa0d5c05d0689069e0d5822d034d0a06220826709dd08961b785608297016c0a54221879204d2056c389015907f61bc856a828f051c44741f98846105c1d641b1871606c20fac25909c507ce121847b09a50486121812109a506ce2cd84e481630c3405841b18922138a0c9c12303c105e6184833c82b7016c00c4151884e20ca099c43509c9048641481ca823b08c40c340cd86ea11d426940cb88ea151205bc81f09a502b624984e281330fb42c54067878a04ca019c3c5004f00c409a400382a2000a010c3dd027900162468489036e07f2001c0050f8e1fe401087eb000600fc02080430faa1fb43fa814d10d5000e3fc80330fea019c3e8800307d205e402e882f000a1f1c00f80270a0e) (q (ReplayFast.packedGroup 6 0x15dc115813f0082025409d857704560ba427d819103ee22543a180f300d6007c39941f78efe134426682770f05068e1d9840682d7133c265815482c30174054415f87ea0cdc1bd415583b2122a09dc09502c21dec09d804b0e0e086c011875b0082133c265848b095a1e92023c75b09a208d411784cd03461cbc223804707d21e2209dc09502c2012c38382ad0ef502e63ad804107161e8a04ac04b02d60fe408a83c5032e02e40af80950096134426783ad02761ddc011815503e30aa43c381ef88b21e4a0aac4cf099a05543ab8791073614c4115837a827704ec011829903de07c4119822f040613341fe85df092617520f8c76107ba16043de8199089a1ee20f7c4cf099a055625280e1094d04ee26784cd0eaa0f740aa8783094a129c19581eb02761ba443e837282ab1d541ee822f0466123c1cd81ef040614c42ac84cd0bb2010c2488785050a0a7422c8778817305540af804b022a1c1c1e283f90e02065c38186fd09a2133c1d681f10e1e04ec027c3dd009e133c26684a50172129a0f8c6fd045e08cc24781ef040607c41fe85d483e31c0c149870503db1164388419789a2133c138887082c713441b3836106b61e0c3bb827108d5057e3b2804b02d6012c37f815f0ece0a6408a83c507f21d4c2688235099e08bc1d68197034a1dbc0cc8162832f11343ba416387fa17420afc4d1099e045413881550ed60f14438415580961f6a09fc2af06710256025816b07f2025209ec78505321c4204ac115046608bc100804b02d60f1404a84d1099e0eb40b5836106ca09c41a28233045e08041fe813d02aa04fc387879105321e0a09fc4cd027e07bc0fb874082ab1bf43ab82990ea904fe2ec84910bad04f61b0836504e20d14119822f040213342ea85dd0bbe125c3b9876103da1d4209dc13b0e020a843bb413b852a0ab43814095899e1334400404b82aa057c025829101ea025404c8233045e08041b084cd06ca0cf4254413982721d9a04ac09502be21d209cc4bf0f1d033e14f82ab0eed025607a816302aa1d6c0af876b0e9202543c483dd01f620ac39b409582c605543ad804b0522057c07a80950332065c3d1811f0e5d02563ad876b0e920a4404a811f0f460f5c07d87370a3a0cac19882090f4d02563ad876b0e9207b4119822f04020a4411a81a300e21e8c07d8737012a0f5c28e832b041102561b083650dde0cfc1a486ec80e3134426680ce8097058c0aa815f00e20254281876b0eb6012c07a874880971344266804b027e07b417483cd027222bc3d14071812a140c0af815509a208bc26682330b4e15d441880f5040207c41e987d9027a133c1b084cd06ca1d04394805100e21d4409d8745067a013c25782e907ce1d3209dc4d106ce0d841ad811504e20fb423583c907961d0c3a5874f024a1d1c15b81e880e30d841b2848f03de01c419f813b0e8a06643df874c827b012c09f8895027a0ba43b78773032209da0f8c15501ea0254433873f03e222ac196875683e303d40aa873f02be1d4c119822f04020d841b283af07da1d8419f833103e201e437a43af84e213442678115075a0f2c45640cf87d2111a04ac5730a8e057c0aa81630b4e1dac3ad80950f1201c40b1815502be15cc2d3875b0a8e02543c483dd009e1e9c1d7813d0a62156429c832b019e0f9c1dc40cf8eb60f74027813d0a62156429c87a3019e1cbc085832f0e910ee626784cd09490ebe0b187a702aa1d6c26884cd032206643d1827787ce111a092c3b9062e0b5413b409582c605543ad84d1046a0d9c1b0822f06b60d9408a82710ef612d43d3846b075e0f241e58125063e1e843d28317068609dc01482d305aa1c7c3ca8095056e068c39781970de112d60b1815502be09c43b584d1099e08bc1198115091e080c37583ad079612d43d248af8322111a375c75b03de08d411783e9034a1e8c0cc80790dd5169e2d38421915e1d4c2108764915f09c42688367099e0d841ad8115115e11ac1d683e9116622d625c87829167223425c87b891631eac446877c915f0f241e5856d07a622b625f875e8adb15b4451c4bf0f59169e2d388a311570f441e98756914715b43e9877d1107112c3c24875898612dc3b945a78b4e130c3b345a78b4e130c3b745a787a222341fa83b10eaa1df43e5878508ae1de22d2c7890ef60a6438343b3876a0ecc3c0405580aa00c40aa807a89ef0f4c27b45a38422219213ec023077609f229cc3dd10e90d7616d802906ba14e2287c5a303e9142e1c4850b03e910661b18359063d0db61c4850e831b092c118818c851b06dc10b828c86d70dc41b585fb0b4a169c451836d06a20d2c2fa82f70bf90a2e20c828a904708e444147f58482041a3f9c0c30fe50a5e021829683fb086c3fa40d3817a034a099c25d0265056e08c815a812308f40a38108808b02ec022400f904607f2003c00f000e0242454c3f10759229e12684de8a17142c2d0450f8a1e0e52452c38903e91f3612581870f9a062a0a5c25906a5016e02d814a91470dbc1b8860086db0dc41b685f6913f16ac2534517848a145a42cc42710b120be11e810886230f242184045862201120a5c14b037e09e2359c37106da0dac35941b9849a0b7426f4167822a059a022c1b900891ad61b7837106da1ad22cec24b0b39059e08b81668d5f08f411d823f0d5d015e02b803100f5) (ReplayFast.packedGroup 6 0x1f7c189831d00d712243cd402580da0074059880d000609fc025801f004a0fcc15e83190da1009600e80b3101a000c09c827f0096007c01280ff063a1b442e682bd019e007c26884cf022a0efc1e480f10e3d009600f82d70db60c743d6806b08921e9200ec01f06b60d9400e817f063e009207fc01f0f5a0efc39240f985aa1b342e480f187ee0eb2012c01f003a05fc001813904fe012c26580250f3603c407c871d027a0b0407f413d803e05fc3cd84cb009e1e5c16d86df08ea1b6a07cc01f02fe000c3cd83bd0272012c2688235099e08bc2658115077e1e5c07c83c5026e04f42e783ad07ca0f7c3ac81a50f32066435f413d89a2133c1fb83ad08ea173209bc4cb01ff1b4423a86d481f309fc13784cb0f2a0b041e886d10b8a1b5436683f508e6103440240f1804a007407f8003003e05fc3cd84c10ed1013e229879e804b007c00e817f004a0b5416b804f019e0efc2298726819f0f14025801f09a2133c08a87ad019e0eb41f283df0eba1f2c3d540cf862e1732027c2d705aa007c0bf804f019e1c5c39284bf0e3d033e00f817f077e1db445187a0809f007c0bf800304fe012c265804f03ae0f243d682bd00a100960018139003e009436d406b8f6e0bbc36c4025803e000c09c85c900961b3413f84d1099e0d841b28115057a0f141d683e106760d1c36e401d800604e400f8735004a203400e86db003e132c36f816b0a4d009600f82d505ae1ce41df8712803b000c09c8735004a133c265848900061cd413f804b003e13442678229099608cc08a873d03c6014409b800d006200d41d686fb05821c4c00e83df0e75009600f822906b6132c119836507920f2c41f87390e7a0c9c16a86db0dbe11ec363400380da0094035836506b60c7c012800304fe012c00f8297019e03c436882c301fe12f41e8873d0aba151c433832d01f21d3a078c31706321c3407f873c819f042c012c00304fe012c00f836106b60d943bd806d063e1e9418b86d10586009406780f1067a1d2419786e2819f1dac3d2822904661cdc0f181c90d91009618b83bd04fe012c1b084cb06ca03fc39b80250a9a146407c833d0e920cbc2c684770df10086433850309a2133c26685c70dae0eb41f783e70eaa1dfc2b18435004101b61e5806c80a31b54368847b0d89013e01b819a8007013c2598051009e123c1e2806d09761b4c2aa883100961e043b8800303ba01ee18c873c800709f422a8002809f012c03d827f099e0d8426683650f060f842c1804f0ea901ee1b2835b078a01b418f827f009613442678361099a045403d83e10b060eb4067804f0ebd033e18b85b880f711643de40038f5a12cc001406d803e133c265817f101a1222029c7b702fe1cea028c1ed003e00c415d860900a601ea025c05100da012c06784590279012e028804b00da1c0c0f887768273007c1b3835b05c20efc16f40cf85420a6c382406d80da014402585a480db012c067405180da0144029c053045e0d84087406d803e00c4148807a80970a44025806d003e015a025c04b00860acc3bd40af897212c43b2816b0f01025625887b680db1c04025c2ab003e010c15687070522015a021c115078a065a00fc01f00da0a44421806d0086007c0ab804b0e060acc3c4406d815e007c0ab804302721e2404a878700da054c1ff878c82a711443c94139803e055c0a9806d022a068c1e580af0216008c3d2828f0685042e26184bd0ee102be021801f02a6055c08a87770eca1dec0d183cb02150256021801f022a02bc1e581a30eee045400f80af0796068c02181390f16055c3c4806d09a2132c04a82d305ae10c40c1871a812b0ed401180948273007c0ab8043022a02bc1e581a305fa012c2688367099e0d6c20582df05821ddc16a85db10e61172057c01f02ae012c05780c785fa0fc40318436815f04e420580af00da010c00f815302ae1d9c06387888283008c4204139828202bc036801f02a604e41e4876d018f031c2b641398282010c00f8153022a04e40d1c4d1099e09c445441418086007c0ab84d1099e04543c487a104e20fc40d140af80da010c00f815302ae13442678115079a02bc0a087890f4209c40d1c3c90759050600f815702a6010c03683cd022a02bc26884cf079e05041e483ad04e21e3422587928283228c3b640af815e1d943bd810b897e1e02057c39700460b5404ac28f04f501b6021801f02a6055c02584d1099e045438386ff0e0609c41f883ad079612fc386404d88a21c42021c01f02a6055c02580430e0e130c37f40438542007c0ab809500861dec011806d0086141c43380af0f4e0f6402682830e9205043d1851502161cba0a0c4d1099a0fac22381a10e5e0bc43ca813b88a21ea2057c4d1099e13341f7813b094e0cac0a0837307aa111c3d1409585460f44021801f02a602540578764812b0a5c15183d10b0e0dcc195801f054602543a188b5099e13341f781ff095d025619584cf099a013404a87828277133c266809587de129200fc04b0276007c37e8755055e055445587d30aea20c400f804b0dfa1d5404a816b06661d7a0aac27109a20d9c1b0835b022a12dc3b0846b079603ce25e875e803f012c00f813b01e604fe25e870c81e705ac04a401f803e14c4115813b012a05ac020813f00d712f43c0401f82760acc04a84cf09960554020813b0346)))) (q (q (ReplayFast.packedGroup 6 0x68c1f4800305ae1c7c3918715076a1232001c115001a0f24021800300921dea00ec00100ca0034021801b05fa0b1c00d82fd0272012c00f86cc801b0004032801b05fa04e4001804b003e1ddc00682c1003a1e2c1df871b05ae1b3200ec0030eee003400d82fd0002019416081390096007c16a86cc801b000400187770046006c02580290f160eec16a827b0a9615ec006817b082200fc3c6400d80061ddc00d80290f160b54000802300960eec13d85470a060f14136801f09a2133c08a8067005a00341d683e107ca01343c887570f1e0e6c0ec87668003006c17e81390006012c2688235099e08a408a8001078a010c3bb8703006600a43c5818b05aa00fc3c6801d004200ba01fc44d0f2500a6001804308a61e4a000c001005100be179872c8053000c00f801b0eee1e24014878b05aa0bf409c860c8053000c3bb801b05fa04e4025801f077e00ac38d817b00520b5c3e7854b106214442ba807d0e5a00bc12f888d0f1900be45582a680030004017827100360bf409c84cf022a01b425e84b70f5a1eec01583ed03f100be000827100360bf409c801f09a208d4267822f022a1e843bd83bf07921c7c0d183ad05ae1d6c1f487a3034a0664319400184e2006c02584d1099e0454017803f00021dec3d183e9075a0f2c3d281250a9a146407a80fb02021d2439b876b03921632000c0010202130c3b24001822a00040d183cb00360b5417e813906b60d9418f84bd01f601ec34040018036102c13882fd00961344267811508ba0fa41d683cb01e60f4c1f483b109a213341fa85751062210400088af09ed00fe017827109a2133c08a87070e160fa41d683cb027d00be20580258866006c17e845c8037000c0128047003600fc3c4802f0e0d00fe02187030576113c028878c8037011c0128003003600fc3c4404d879a0f7c1f083e50f1a1e443ab840108ca044c1ce403f800607ba00dc043008e01343d1877b0046009400d83bb04e2012c00f8235045e04541ae871f006a02e40b283f1064a018c0d1815b107a07ac1e580ab0656039c3d28749007e034445d8332809b011c021813b0049011e0238025009e000c029802f009a1c2a027c047004a013c001805382a61e32027c047004a006c1d8805302d6013c25e87b6809f134426683e9088e0644027804b02aa015602084f680a709c401284d1099e045402983cd075a0f2c085405380360ec402583f50aee08ac025806e80a300c4219804b003e08d411780550fc21d5c39681ad033a18c2017c01f005d013e00f836106ca0fc41928063029a07ec045404787e6009400d84330996133420584f508b5006e001801b0f16115c3c9401b8096007c26884cf022a09c4021801b0ef61e841df83c90e3e068c1d680290eb60f341f487a3033216040178706803709c426884cf022a006c1f483ad079211443da402f856e015a00dc04f008e012c00f801b0f5600ac181860a8037012c00f888d0aea15dc418822b0036014401180290e1200bc39040518036012c00f8051026a0f2c1a187ac80a3012c018806f0e11006e025801f044200ac00d83da809f000c08a877d079201260578162808f09c402584d106ce0d841ad8115008e22c444683c9034611ac21087b902d60252023c5751062012c00f80470f560efc39180290aba0d0c029404784e213441b384cf06c20d6c08a804707da11ac0fc83cb097a1eb2023c5730a06011c138801f046a133c1148361045e0d9408a816507e20c9403181a303f204b441e818b02b6039c19f4047803e08d4114822f034a011c22b818b0eba00bc0cc84fb0e11011e025801f0ec6066427d86bd056e1c42012c0030f0e010c3ca802500061e1c021879504e213441b3836106b604541e5846b02d61e7425c8768805713442658310804b12f43cd40218062220200ec6f70bc203c2001c0030272012c00f801d0ef20084399817f004a1dec1e883b300561c641fa857310ce011c44b872a808f012417887dc8057021c012801f003a008439980370006012c015817b030208843be402b846a08a43c2804700561aec225818a808f09fc15e4021800600743bc801f00421df4441877f05de183a015c02b0ef100860598003003a04e4025801f09a2133c26584cd022a102c012877b07a20ec41fa8573008e171c36a86cd081e1aec22e8051004221cc3c1804f0ea90146025801f06b6132c1b283cb02560c9c0288780809f219c281826f02261ba429c8495092e0e74372840d0dc1011e13f8003057a009600e80030096007c08a83c5004a1de426884cf0b8e0eb41ef802b8efe0bbc36740258ef2134426783f70f0a0eb4226877f05de172a00ec0030272012c00f84d1099e0454012802b078a03e401583c5003a02cc001804b003e0454023880d099e132c244404781661344267835b06ca0c9c3cd8137063a1734078402b804a007401580b3000604e4025801f06b60d9402383cb064e013c1e8806b0f921e6a035c841105a0e62027c7950f4a0b5418e86da808f00941dd801d0056000c02584cf0996011c1e883f50fbe15d4189831d106221040354047804a0eec205801d0056000c09c827f0096007c2688235099e08a43ca82d50d9a172413d82c10a8e152c018857b026a05ec20887a310e6062c023815d0eb5009600e80030096133c26580250f2e0f24027879507a2) (q (ReplayFast.packedGroup 6 0x742fe40658d3e17f4007868306d6007600e85690a42164440483750a8a0edc06580b3010e11c420582e70d2900a6014869f00ca10bc34181b300521a7c032804f07021a54213836b0bfa0e542b4852110d2192c335882f010e1fe4309402980521a840a887eb0c710546335806500d205440d9868282a30194335806905fa10a434683010cf2075c231406984ae17f4124836b072a15a42b783a909f2184c1358123033e192a014c5fd00ca0dac3358029072a01a42b4856f0c7214842c884f910c620242a2802b0496072432540298cd617f40a886830052150405b406984b217f412484c7020a0dac0a58395032a159c2b4861300d214842c883a9024620242a281c50c95056e17f8435029505462fe866b035a215c05b40658cd6189c032869f02a21a842bf81b482a319ac31385fd04b2054434185170636147c2cd817e82a319ac12c862700ca1a7c1b584dd084a093432581510b361394219815b05fa117a0adc395030615ba032c0650d42026c2208639035e19aa032c68d0bfa0dac335825900ca0bf4180867902b6075e1fe861282b706c40ad846080cb0e542b485210b2201920dcc0870816044432541b5835e18e20d9c2ff0d1906c61be851f0b1e019603283b6835b0df41c4801d869e0e5434a82fd003901861f6806083530e0402a84d680c320f4030805d09f906962018832824310e409041a386120e4c19f410f87220254087419d8b4214f400b419b89fa05ac02e8083018e02a2072c43d01c9066613484a30409065e2518112832309a4430418781160c820c1c4f9112506061f681e882a314fc449401d82a211c43d884190816007442e417f897607d20bcc2cd011505ae1c8817882d3148c3f34167818e043a0b1c68705fe1a420afc3b709aa0de42fb415186fe1f442a280b30b2e1ffc3f440b784b208fc1b7826b0976130405b88a4822b04540a8411b822a046a071c11501c503c608a80f081a3045406840cd822a0332064c1150191031e08a80c68173045405c4155822a0552057c115015d02ae08a80aa812b045404a408b822a022a03ec11500f901ee08a807a80e30454038406f822a01ba02ac11500a9011e08a80468033045400c415d824a0d8c2af4115822a16a20adc433036500de01b81da819f04a406740e1871e0382092c37f024900f6150803c81c3038444d412189e60482089c26702250036126800c818308b40604157883a15aa0aac4cb0fed04761e0811c800300042c44153849e106a060c235018105461c780f109d9053610980908283132c40e413f849e132209ec261100d010e1bb8042827702cc42d4139841e08fc2b284d2826b030c428412d8ae209aa08bc38105e9045609a8117022a04040b483fd025904de15282e4826b059c03c812d8b620d442de412586060b7a090c413024213bc1aa835f1066089c2044121844608b441983590811046e05c84ea81cb127c0724119841e06d2089c44109e1035e24280d682171a94249865c821300f43e040ff8352046406340f9836e085c0f140f582ee0a2a079c3c3106903c624f8499008d039e292802a808708f4021802a81cb0e3c27440e380ee01cc00c401380261672068c0130371033e009811a819b004c07140c98026110a063c01308dd028600980a08183004c3e340b9802615f2057c01303f102ae009843a812b004c072408b8026030203ec01305d501ee00982f680e3004c186406f80260b7202bc01310fd01560098480808f004c1d6401980260062019c20f10c9009636082110d85007e118822703bd004e2df8057004a004c2d7823d003e0d2c02a84cb070200cc0238813090a02cc1c885d3100614042a188850bcd0156138827500461792012c5bf00aa0092036c23d0b4501ae13080d9042e09e2009c0130b7d00ae11e802a804b0d3c012406785720c6a032c24503020422031c001046a08a40c3404b84ce012a009c01300ae007c2e0405780aa0d2c2e1405584e209d4011401389e6004a00bc2ff0729004e286801301b603641d340138026005c1c982690afe222a029c2610a690146127842709b1013e1278150809b084c23b823f0ac204842cc821f0ab5012e22081a88093096411c81b11109011e13a83810641010e2c9810680830a8415982ad0fe100fe1c78368807b0a5414f87c2806709d4450402f85561f1200fc01f0b7d003e007831a805b085c403401f86a2007c2df824906fa16dc1c383950ad214842c888090a8a0334059847103b616e200fc01f0b6500ae12c826a803f16fc00f834b0b7500961a585e2803f0bf413882bf004a007c1aa80f5060d00a612485210b220b641ba40258b6e0bfc2da402387221812010c47101661f4200fc27305da0b84205801d810e1f9200dc309103205e2006c4850519000e1248815076d000600680030086000403280c70035000e001800d0086000400d804b003a0ec400f875500820154296819100e21dfa00fc01b0006012c000800d008600740a088310aea14240aa401d8ef61d6c01183bb05aa032413d4003801a010c000804b00061df43d08023076a00743ae83d302bd00760018115099e13440068271003a1eac1f483ad07961eb4000877d0046012c00f825f0e6200f4256401d80060034021802480070074006804304e2000400d82fd0272012c00f84cf022a0efc1e4802b03f2) (ReplayFast.packedGroup 6 0x64402d8115009a12ac02c80f080b705cc20a40598606092c09583fb110e162c163404d822a036c08f814f054a037c18182e500270234054400981b6008c022839100260c24061889d067a0fb402682650196218400481e901c6040c0ed880d039e1eba026c0db0722004c184833d113a008c061803500c605940478217027900d603d80228027036c01180450722092c009816f0a520994065803510c216ac05f87cd0156122408a882703fa03e419288290681004e1b58023009a0bf402c805b00e6123c2858151099a0454009407385fa036c28686e706820c3c15a8287015e0dac0a881b30295016e0118059009a0bf406d836b1112115c228805b091e004c28581508027092c0c882690932127c23687cd012608c4095801280b716140a782a5068213d445382870a9e01ba02cc305009b036c1b5802300b212ac0d6804d019e0254130852300b604f2026c023099a0644026809b0a1a0e1421c818b01e20cd41fd82bc80b3036c0118889095606b402c84f5084e02640678073010902de34482ff0d2501ce0d680db08fe02dc03981bf056204f425340b788fe092c08180b703a6129c03782610fc5021624780db008a0e441b5824b0faa229c1ab8359067a0a240b2828700ae006409e84a70b560434042808702aa0544417881f1149033e1b58217012902de1f683e105890266213836b0496053c1a088a7050e01bc0b98551012b05e40c1817f02a10166022819104d2045423688810562025424c809900b20e841fd886d0339016624c84e7049603c400981730282061420480590106033a04cc101031a0b1c08e8012812b045413483910496161421c80948053139c014408f87da21dc0ed407b86121b9c06d816b07da01141258191022a1264236805d110e015c0cd812b031e011a031c31500f20262029c3e3068101361c8826909e613b404d842d087203c2019c38301a100a60ab80f08047014c1b580230c8217cc333834f0cd200a42b485210b221fd40598817022e19ba014c387002e1994010807b0cdd008e014802301fe0e04127808e8047013405b806300520c241b58053027e159c2b4856f106e148427c880300660584059809d10a2008c13f815302221a1a0a9c38705920bfc17d413f870e0c2400b81110d0e10a41bf886b011a008c1448186822308e4010821308ee04e4096865504b20384344404d816e018c0298029009a1804088856f09f200cc44985f101c2180a088c38706d6005c03d85f6809b0e1c1b58561009a165c059853d10a2005c2fb40b78bde018c014836b00a602dc32780ff0ca201ec322815b006a18b207fc111005102de1c380210c8a005c2b784f900da02dc31f80e10ca1018e40785f90c8e00a4184836b0722018c34884cb049e0e041b480230dce0fb4247813f09e61a4c07f816680c708e423b8139025a1b9c32b825909461a4a014c063070e054c0aa815d032a15a42b7852109f221a40da88930d3600a429d4195870e0dac00b8179085e0d3c014c239042600d4279863700521a6a0aec36b02ba15040198183069e0e444498823032a095c3fd84410c6d05561a785fa82a70d3c32440638bf21a2c32388690a42150440780631045023e06d8427006a023c26f413f834a0552088c38109e6054a010c0e900422142029c36b0222198c32085f30cce0c041c383950ad214842c888690cd20894029866e822304fc0dc8391032e00cc0e283010222194c3fd88230882095c31841c582ce195c411869304ae1fec2208634832f071417e836b0a8214844178087032e0bfc180867308520b8a0e2c5f5060217e20dcc6430602191a09fc13f0372014c25541b986d6065c1c383950ad215bc0ae84f9061200cc0c081618322148c0b08660832f0d4433a413f86a2190a032c38f032d014e2138381049e013c26f84f301b6023c01ac24f04ca014c09f8065006a21820d9c43308b5060606d83910dce060419e4035806a22020cac1b30d350576290859102ba0654300869910d2193a0dac6690bf601b432c41b38c06194444886a680d301a40468018835b086c29541ab869e18420cec0af008e04ac299419590de1ff208fc3410b0a047c27e418b880a0b420c4c25f024902560c5818902e204ac0948047012a015c087830f035504561348417084603c408a844b0b09063e21c840883070d3c32c417f87120d3c056819d0d1505e61a7868082cf224c3234161912618fa0aec6690cde07cc3204159870e1a4a0a8c34f0d35053e1ab814e829b0d3c334414184620742092c1b7041501a603480188223198c32188930cf903fe29288a4819709940b3408f89960e44184887b02d611f41b483ed094e015429182cf02c101a602b85ac806708e40194065884e206a031c21f0395001e435812502ba001c0bc4053831e04fc1e5824f084a206c01a816f00a609940ac81410a2611a40558157008d014e1328429049605bc29481110b56018c04780ab0fae03fa00ec01d0d3a0e1c346401d803a1a72014c43510990076014801d09e61a8400e836b0bfa19ac12c8053069e1a541a8868d0cf2005c34184250fe621ac32580870299014e12c823d0ace15bc2cd84f9015a07d413588930cb6123c10680530c95007603286270d3e0dac2fe866b0d1a0074341801705fe15a403485210b2218e41ba83b7102e06e200ec69f06d6))) (q (q (ReplayFast.packedGroup 6 0x26003801b0696007400a839101b62274247801f0d6a142c0048664802b006c1c0834b003a0c241c880db067a22741f6848f000e007c1c4800106d600ac42f8523004e094c1328877006a138c191808d002a04ec2cf402b8722036c44e8309067a0e04265833500ba020c045811680430084184839101b60cf41bf818100ba02a4181807e804f036c42f825306d90086184839101b60cf4132886100ba029405e401f8c56180c00380b701a2007a003c01b06960074184839101b60cf444e83ed0042148c24e818100e2001a010c39101b6227404d80e8803f0dc4033868880370d3c334801b069e18940d7863680370d3c334834f00360334000836b0c9215fc032869910de04e432c401b8036036c0aa8371069e0004312869b0c9219a412c8893015e084c29f86990a2e02442cd8681010e12ac45283030706109424781368037053400e834f00021a6c0248648802b17ac0d785ec8003070c0008020802300244288664800b00f407280048003000400887b3000200442c58101014a02ec0668015008a01d4018801a802300042bf800100221bcc00880a5014e02ec00f87ed018e009c06680330071009e0ec8036803f029c05280bb0022086c0008013003e133401380450932127c017804101e600aa020c001099a004401380450026126424f802f014e029405d84ab01d600e604b8038805f09940ea81cd025e0282013c0010fd6029c008821b0026007c1d1802710721164165402b83ce1112013c00100260074030802f05860d1c33b40118002004c00f8011004e13f4077802b010a012c425808e8057000401384fd01de0044009801f07460994270805f011e119c06481a6804f029405380bb0c0d007e0db80d9042e037427e8607014a02ea00dc01f0889004e1c98112800b1aac10886ac80030004009802b036e120c10b88470452089c07d80d9111e052403584f5000a07940188027008a22fa002c0fb036e085c06c888f029201ac13284670a3605a4022802303d2068400d800501e602c2015c001042e0334008c0db013a0112000c041005603dc08080fd019a004c04b84f504ca21840228039014e0e441328001025e05dc04f843108be116c00883048057013413280bf019a036c430802303020c2401540418082011c0fe804d819a01160228058808f004c02080cd043609941c880db10c201140318059104a0e9405f8075024e008c0f48345061e1224429816c808303340d580338fda037c02c402b8956008e03b81028027132c1268013036e036410b80dd0aa2223c0ba81490176008a009c013019a086c132839101b6218402280cb017e01d43034013819a004c0198041041a011c05b80350bd200ac29f834f0b3602b4365404780261acc0c1815104b60132020c26510c2029c05280bb008a004c06d810301c612aa01ec6b90d6e01b435440338026036c126883b0066109423f80ab01ea011c01e845d07c2014a01ec303095500ce1cf83a1006500be0618041007a00ba072c24506e2041a011c2650a9201bc0f1401180462124008833c81bf0c2442a4009801217cc337800f0c3d027605f810280430274010862e813b0274010864081af01843df8584819f13cc194409d8042033c0668191013a036c0228393099a11b40a6816b033609fc42280350be6199c28282c90cc9033e01086710be60dc4066825d0cce10d41a9834f006a04d4334401584d2148c00a8199094603b4092821504bd0086067862d019e00840668013069e18da010c069019e18f430c85ed001e0d3c319863700420332067c0cf035e01a430d40d187120562067c069035e0eac1a7862500c603361a5801c80c70c2406d816b00c61b9a034c34b00d103161be84c70362000c0be8090817b0dfc0c340b1878e116a051c251046d026e254887707da05aa03ec1bd017a02c202ac4f30242026c02a4033885600ca02ac12109e606a402a841f014601f202bc4f301ca015a05dc0bb017e0062051c0b90145030e0208108815f11dc109805a81370e7c21e811a8133092c2a8409589e60144090850d01360f9c037409382461334125855102e2098c0db87e3025604a405c80cd0b0a062427e408f8462089c0f1408d847608e430d4085887e050a03dc5f1001e1872039c487018a213a034c0090039016e11e812c80af13cc090824d00ae01bc1ab84d9083e01f407881ba80af093403784da809b124c1b6403f8cfe103c31140358cca0bfc33340178d5e005c123402d871e1fec251802c802300441a0402d8342081a014c4cd007d008e14383e1068100561c787fa80230c3c253400b802a002c008810e802f090c12086b08013008c0168135001219940148023005a0ca433785f304920dac1258667006a0e1c00b86710ace15a42cd85210b2204cc1ba815f104218ba01ac391005a00a414080348053008c026802d0a52216427a838f022600a40b78057009501661c880db0195015e08a87cc809b008c016885909ea008c03d802d80120532009c38101ad0026009802302de092c06d80450722032c09488990011004e0048429009a008c09a80db0722004c2558303035a00b419e83570a6d00b6022824b07da05941448059021a11b40168057113d004e0048023026a12ac06d814f054a10a418180df05ca004c02cc04504962184034822d102101360118009026a) (ReplayFast.packedGroup 5 0xd2003c0030052000406c817b002a000443c801b005a001a001c17b0002000c006887900aa001400a400d80460002001c001004a002411e8017001a01ac2478003003e0082001c001001221e4002802a8003009400480170062095403685410a42000423c805b00060dd4404802908e2102c04380b30032009c173803880330094004803100da1504290800106ea021c12a80170006102c057800b0ff20062015c1af005d006e00c821b0012006c0188255004a002c057800080470364010801300160094004823d002e00dc024803b0069003e0998022800300440048017001e13cc012823d0001003e01e802b009e0e04014805108e200940048031001e0464005402b801200ac012403d8012009411e8017000215fc00a402b847a005c000c0090042000400fc03500270e34011400f819e015c0148007868e0072002c0a700ca035c00e80250022133405280170026123c250849b068e00a400280c7000e002c2bc821700e6009c05c80c1001e1054015400788ee205c2ca834d09fe007c26280e3000d00ee00e848f10f500e60158089004900de0048029006e009405a800a806f005c0108025008600a201ac2590a1d00ce266809303ce026200bc009002e08440184017802e002400c81b7041a009413081e10fde051401781af004e092c09181930fc60c2c238806f01661f4400840018002042a018c0010cb900be000863a80570004342402980021a5a013c0010c51009600085fe80470004347402180021a9200fc0010cf5006e10c80198002185200ac0010cda0054314401780021934109866c802b06bc31d401180021a8a005c0010c990026336800180d20002003c3f30585001606a807c8003001400382690726133400d8001019a064406d80e106120cf4005846d034601740cd81c1015200a404083810145001600480070036005400f80a5014e022c00280cd01b6038418481810022008c303801900f200840694011806a0bf4000820d043a154c205816305f2095403d8654800b001c1c9801f014e006c052808b0012005435a8001002e033406d80e106120cf40c0802700f20adc09881db0076185c23884d30022165c2cc80250a0213e40e38004804f033400f801b000e038405380a5011600540048607041a155c008c6b50002009c1ca83870022195c34881390c8d009e35a8001002e15a42b7859109f2134c00888650cbd00861188444803f001c0c880cc802b15fc00340098036001c06680210321001e003801b0696007400a86b50002005c1c880db113a123c00f800902c600d412c88a50b3e166c2c884d5007e0bfc31086450bee04140cf880b0189)) (q (ReplayFast.packedGroup 2 0x840098035091e124400e80ed0a5e0032001c0170012009401780030042039c0054003804a00bc00482570006009c000823d002e051c003400b801e0082003c007012a015400588690051001e00b8009002202bc02d8809001611c405980328007000c0008025001208f400b8007004200dc009806b091e) (ReplayFast.packedGroup 0 0x2000c00388790afe0012003c00100360094004823d002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15328 : (runProg 6 (evenMask 217) (s15328,get4 s15328 0) p15328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h64 h76 h79 h80 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u76 Z804 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s15328 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1407,(R u49 Z2682 49),(R (R (R Z4766 u8 8) u72 72) u78 78)⟩,⟨(R u65 Z232 65),Z1787,Z2989,(R (R Z4869 u8 8) u72 72)⟩,⟨(R u80 (R u76 Z608 76) 80),Z2035,Z3337,(R Z5992 u98 98)⟩,⟨(R u24 Z1111 24),(R u109 Z2361 109),Z3825,(R Z6560 u98 98)⟩⟩,⟨⟨(R u1 Z38 1),(R u29 Z1483 29),(R u120 Z2772 120),(R (R Z4804 u8 8) u72 72)⟩,⟨(R (R Z324 u8 8) u15 15),(R u44 Z1827 44),Z3043,(R (R Z4893 u8 8) u72 72)⟩,⟨(R Z906 u20 20),(R (R Z2184 u98 98) u108 108),Z3452,Z6084⟩,⟨Z1193,(R u113 Z2507 113),Z3885,Z6656⟩⟩,⟨⟨(R u1 Z91 1),(R u29 Z1506 29),(R u120 Z2822 120),(R (R (R Z4827 u8 8) u72 72) u96 96)⟩,⟨(R u76 Z500 76),(R Z1867 u98 98),(R u60 (R u44 Z3068 44) 60),(R Z5340 u20 20)⟩,⟨Z967,(R Z2239 u108 108),Z3615,Z6252⟩,⟨Z1304,(R u113 Z2549 113),(R (R Z4044 u8 8) u72 72),(R Z6839 u98 98)⟩⟩,⟨⟨(R u65 Z129 65),(R u93 (R u79 Z1591 79) 93),(R u120 (R Z2891 u88 88) 120),(R (R Z4848 u8 8) u72 72)⟩,⟨(R u76 Z548 76),(R Z1972 u98 98),Z3211,(R Z5389 u20 20)⟩,⟨Z1030,(R u109 Z2320 109),Z3738,Z6444⟩,⟨Z1355,(R u113 Z2603 113),(R Z4592 u103 103),Z7541⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1411,Z2731,(R (R (R (R Z4788 u8 8) u20 20) u72 72) u96 96)⟩,⟨Z267,Z1800,(R Z2993 u124 124),(R (R Z4875 u8 8) u72 72)⟩,⟨(R Z695 u16 16),(R u109 Z2110 109),Z3352,Z6012⟩,⟨(R Z1144 u88 88),(R u45 Z2385 45),Z3861,Z6580⟩⟩,⟨⟨(R u1 Z42 1),(R u93 Z1488 93),(R u120 Z2776 120),(R (R (R Z4808 u8 8) u72 72) u112 112)⟩,⟨(R (R Z349 u72 72) u103 103),Z1831,(R Z3048 u124 124),(R (R Z5073 u20 20) u78 78)⟩,⟨Z926,(R (R Z2188 u98 98) u108 108),Z3489,Z6108⟩,⟨(R Z1198 u88 88),(R u113 Z2514 113),(R (R (R Z3986 u8 8) u20 20) u72 72),(R Z6672 u64 64)⟩⟩,⟨⟨(R u1 Z101 1),(R u29 Z1510 29),(R u120 Z2867 120),(R (R Z4831 u8 8) u72 72)⟩,⟨(R (R Z533 u12 12) u15 15),(R u45 Z1873 45),(R u45 (R u29 Z3121 29) 45),(R Z5345 u20 20)⟩,⟨Z980,(R u44 Z2247 44),Z3633,Z6272⟩,⟨Z1323,(R u113 Z2555 113),(R Z4280 u20 20),Z7029⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R u93 (R u79 Z1595 79) 93),(R u113 Z2928 113),(R (R (R Z4852 u8 8) u72 72) u96 96)⟩,⟨(R u79 Z555 79),(R Z1976 u98 98),Z3258,Z5441⟩,⟨(R Z1038 u88 88),(R u109 (R Z2328 u77 77) 109),Z3759,Z6504⟩,⟨Z1359,(R u113 Z2613 113),(R (R (R (R Z4752 u8 8) u20 20) u72 72) u78 78),(R Z7545 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u60 Z1420 60),(R Z2757 u56 56),(R (R (R Z4792 u8 8) u20 20) u72 72)⟩,⟨(R (R Z294 u72 72) u78 78),Z1818,(R u60 Z3005 60),(R (R (R Z4881 u8 8) u72 72) u103 103)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2122 109),Z3375,(R Z6028 u64 64)⟩,⟨Z1148,(R u109 (R u79 Z2421 79) 109),Z3874,Z6596⟩⟩,⟨⟨(R u65 Z64 65),(R u93 Z1493 93),Z2785,(R (R Z4816 u8 8) u72 72)⟩,⟨(R Z455 u77 77),(R u44 Z1836 44),(R u60 Z3054 60),(R (R Z5146 u78 78) u96 96)⟩,⟨Z930,(R u44 Z2199 44),Z3505,Z6152⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R u49 Z2523 49),(R (R Z4010 u8 8) u72 72),Z6683⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1552 u78 78) u96 96),(R u120 Z2874 120),(R (R Z4837 u8 8) u72 72)⟩,⟨(R Z538 u15 15),(R Z1920 u103 103),(R u109 (R u93 Z3151 93) 109),(R Z5375 u20 20)⟩,⟨Z988,(R u60 (R u44 Z2259 44) 60),Z3641,Z6288⟩,⟨Z1341,(R u49 Z2578 49),Z4384,Z7285⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R u113 (R u65 Z1701 65) 113),Z2946,(R (R (R Z4858 u8 8) u72 72) u96 96)⟩,⟨(R u76 Z593 76),Z1984,Z3263,Z5544⟩,⟨(R u93 Z1076 93),(R u45 Z2333 45),Z3765,Z6524⟩,⟨Z1370,(R u113 Z2617 113),(R (R (R Z4756 u8 8) u72 72) u78 78),(R Z7735 u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u76 Z1447 76),Z2768,(R (R Z4799 u8 8) u72 72)⟩,⟨(R Z298 u78 78),Z1822,Z3037,(R (R Z4887 u8 8) u72 72)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u44 Z2151 44),Z3417,(R Z6064 u98 98)⟩,⟨(R u24 Z1155 24),(R u49 Z2491 49),Z3879,Z6616⟩⟩,⟨⟨(R Z87 u98 98),(R u29 Z1501 29),(R u120 Z2815 120),(R (R Z4820 u8 8) u72 72)⟩,⟨(R Z483 u12 12),Z1854,(R u60 Z3061 60),(R (R Z5316 u20 20) u96 96)⟩,⟨(R Z957 u20 20),Z2235,Z3589,Z6216⟩,⟨(R u93 Z1286 93),(R u49 Z2527 49),(R (R Z4024 u8 8) u72 72),Z6696⟩⟩,⟨⟨(R u65 Z125 65),(R u29 Z1557 29),(R u120 Z2883 120),(R (R Z4842 u8 8) u72 72)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1940,Z3206,(R (R Z5382 u20 20) u103 103)⟩,⟨Z1023,(R u109 Z2315 109),Z3649,Z6420⟩,⟨Z1348,(R u49 Z2589 49),Z4512,Z7514⟩⟩,⟨⟨(R u76 Z187 76),Z1734,(R u60 Z2962 60),(R (R Z4862 u8 8) u72 72)⟩,⟨(R u76 Z599 76),Z1996,Z3318,Z5841⟩,⟨Z1091,(R u45 Z2337 45),Z3800,(R Z6540 u98 98)⟩,⟨Z1394,(R u120 Z2661 120),(R (R (R (R Z4760 u8 8) u72 72) u78 78) u103 103),Z7835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1408,(R u113 Z2713 113),(R (R (R Z4767 u8 8) u72 72) u78 78)⟩,⟨(R u65 Z233 65),Z1788,Z2990,(R (R Z4870 u8 8) u72 72)⟩,⟨(R (R u76 Z615 76) u108 108),(R u120 Z2068 120),Z3339,Z5996⟩,⟨Z1140,(R u109 Z2363 109),Z3830,(R Z6564 u98 98)⟩⟩,⟨⟨(R u1 Z39 1),(R u93 Z1484 93),(R u120 Z2773 120),(R (R (R Z4805 u8 8) u72 72) u103 103)⟩,⟨(R (R Z325 u8 8) u15 15),Z1828,Z3044,(R (R (R Z4896 u8 8) u72 72) u112 112)⟩,⟨Z920,(R Z2185 u108 108),Z3454,Z6088⟩,⟨(R Z1195 u88 88),(R u113 Z2508 113),Z3886,Z6660⟩⟩,⟨⟨(R u1 Z92 1),(R u29 Z1507 29),Z2828,(R (R Z4828 u8 8) u72 72)⟩,⟨(R u76 Z501 76),(R (R Z1868 u98 98) u108 108),(R u60 (R u44 Z3072 44) 60),(R (R Z5341 u20 20) u96 96)⟩,⟨Z969,(R Z2240 u108 108),Z3618,(R Z6256 u98 98)⟩,⟨Z1307,(R u113 Z2550 113),(R Z4168 u78 78),(R Z6842 u98 98)⟩⟩,⟨⟨(R u65 Z130 65),(R u93 Z1592 93),(R u120 (R Z2892 u88 88) 120),(R (R (R Z4849 u8 8) u72 72) u96 96)⟩,⟨(R u79 Z550 79),(R Z1973 u98 98),(R Z3234 u64 64),(R Z5397 u20 20)⟩,⟨Z1031,(R u109 Z2322 109),Z3739,(R Z6448 u64 64)⟩,⟨Z1356,(R u113 Z2604 113),Z4652,Z7542⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1412,Z2734,(R (R (R Z4789 u8 8) u20 20) u72 72)⟩,⟨(R Z270 u8 8),(R Z1814 u103 103),(R Z2994 u124 124),(R (R (R Z4876 u8 8) u72 72) u103 103)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u109 Z2115 109),Z3353,Z6016⟩,⟨(R Z1145 u88 88),(R u45 Z2394 45),Z3866,Z6584⟩⟩,⟨⟨(R u1 Z44 1),(R u93 Z1489 93),Z2777,(R (R Z4812 u8 8) u72 72)⟩,⟨Z406,(R u44 Z1832 44),(R Z3049 u124 124),(R (R Z5076 u20 20) u78 78)⟩,⟨Z927,Z2189,Z3495,(R Z6132 u98 98)⟩,⟨(R Z1199 u88 88),(R u113 Z2518 113),(R (R Z3991 u8 8) u72 72),Z6676⟩⟩,⟨⟨(R u1 Z102 1),(R u93 Z1531 93),(R u120 Z2868 120),(R (R Z4832 u8 8) u72 72)⟩,⟨(R (R Z534 u12 12) u15 15),(R u109 Z1905 109),(R u109 (R u93 Z3141 93) 109),(R Z5356 u20 20)⟩,⟨Z983,(R u60 (R u44 Z2248 44) 60),Z3635,Z6276⟩,⟨Z1330,(R u113 Z2557 113),(R (R Z4284 u20 20) u103 103),Z7087⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z1629 u16 16) u64 64),(R u113 Z2933 113),(R (R (R Z4853 u8 8) u72 72) u96 96)⟩,⟨(R u79 Z556 79),Z1978,Z3259,Z5522⟩,⟨(R Z1040 u88 88),(R u45 Z2330 45),Z3762,Z6512⟩,⟨Z1360,(R u113 Z2614 113),(R (R (R Z4753 u8 8) u72 72) u78 78),Z7559⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u60 Z1426 60),(R u120 Z2762 120),(R (R (R Z4793 u8 8) u20 20) u72 72)⟩,⟨(R (R Z295 u72 72) u78 78),Z1819,(R u60 Z3006 60),(R (R (R Z4882 u8 8) u72 72) u103 103)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2136,Z3382,Z6036⟩,⟨(R u24 Z1149 24),(R u109 (R u79 Z2424 79) 109),Z3875,(R Z6600 u64 64)⟩⟩,⟨⟨(R u65 Z66 65),(R u93 Z1495 93),Z2787,(R (R Z4817 u8 8) u72 72)⟩,⟨Z459,(R u44 Z1838 44),(R u60 (R u44 Z3055 44) 60),(R Z5158 u78 78)⟩,⟨Z931,Z2209,Z3506,(R Z6196 u98 98)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R u49 Z2524 49),(R (R Z4012 u8 8) u72 72),Z6684⟩⟩,⟨⟨(R u65 Z116 65),Z1553,(R u120 Z2877 120),(R (R Z4839 u8 8) u72 72)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1924,(R Z3181 u64 64),(R Z5376 u20 20)⟩,⟨Z1017,(R u45 Z2312 45),Z3642,Z6408⟩,⟨Z1343,(R u49 Z2579 49),Z4448,Z7312⟩⟩,⟨⟨(R u76 Z176 76),(R u113 (R u65 Z1704 65) 113),Z2952,(R (R Z4859 u8 8) u72 72)⟩,⟨(R u76 Z594 76),Z1987,(R u120 Z3292 120),(R Z5606 u96 96)⟩,⟨(R u93 Z1077 93),(R u45 Z2334 45),Z3793,Z6528⟩,⟨Z1374,Z2628,(R (R (R (R Z4757 u8 8) u72 72) u78 78) u96 96),(R Z7761 u98 98)⟩⟩⟩,⟨⟨⟨Z35,(R u76 Z1453 76),Z2769,(R (R Z4800 u8 8) u72 72)⟩,⟨(R (R Z299 u72 72) u78 78),(R u44 Z1823 44),Z3038,(R (R Z4888 u8 8) u72 72)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2155,Z3422,Z6068⟩,⟨(R u24 Z1158 24),(R u49 Z2497 49),Z3880,Z6620⟩⟩,⟨⟨Z88,(R u29 Z1502 29),(R u120 Z2817 120),(R (R (R Z4821 u8 8) u72 72) u112 112)⟩,⟨(R u76 Z488 76),Z1863,(R u60 (R u44 Z3062 44) 60),(R Z5317 u20 20)⟩,⟨(R Z958 u20 20),(R Z2236 u108 108),Z3595,Z6220⟩,⟨(R u93 Z1287 93),(R u49 Z2528 49),(R (R Z4028 u8 8) u72 72),Z6704⟩⟩,⟨⟨(R u65 Z126 65),(R u29 Z1566 29),(R u120 (R Z2888 u88 88) 120),(R (R Z4843 u8 8) u72 72)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1943,Z3207,(R Z5383 u20 20)⟩,⟨Z1024,(R u109 Z2316 109),Z3651,Z6428⟩,⟨Z1349,(R u49 Z2590 49),Z4556,(R Z7523 u98 98)⟩⟩,⟨⟨(R Z190 u72 72),Z1735,Z2965,(R (R (R Z4863 u8 8) u72 72) u112 112)⟩,⟨(R u80 (R u76 Z602 76) 80),Z1999,Z3319,Z5964⟩,⟨Z1095,(R u45 Z2338 45),Z3813,(R Z6548 u98 98)⟩,⟨Z1395,(R u120 Z2666 120),(R (R (R Z4761 u8 8) u72 72) u78 78),Z7844⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1409,(R u113 Z2719 113),(R (R (R Z4784 u8 8) u20 20) u72 72)⟩,⟨(R Z244 u77 77),Z1789,Z2991,(R (R (R Z4871 u8 8) u72 72) u112 112)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z2078 u72 72) u103 103) u112 112),Z3341,Z6000⟩,⟨(R Z1142 u88 88),(R (R Z2381 u78 78) u112 112),Z3854,(R (R Z6568 u64 64) u98 98)⟩⟩,⟨⟨(R u1 Z40 1),(R u93 Z1485 93),(R u120 Z2774 120),(R (R Z4806 u8 8) u72 72)⟩,⟨(R u79 Z340 79),(R u44 Z1829 44),(R Z3046 u124 124),(R (R (R Z4897 u8 8) u72 72) u112 112)⟩,⟨Z922,(R (R Z2186 u98 98) u108 108),Z3456,Z6092⟩,⟨(R Z1196 u88 88),(R u113 Z2512 113),(R (R (R Z3978 u8 8) u72 72) u78 78),Z6664⟩⟩,⟨⟨(R u1 Z99 1),(R u29 Z1508 29),Z2831,(R (R Z4829 u8 8) u72 72)⟩,⟨Z505,(R Z1869 u108 108),(R (R u60 Z3074 60) u64 64),(R Z5342 u20 20)⟩,⟨Z971,Z2241,Z3619,Z6260⟩,⟨Z1317,(R u113 Z2552 113),(R Z4273 u20 20),Z6850⟩⟩,⟨⟨Z141,(R u93 (R u79 Z1593 79) 93),(R u49 Z2895 49),(R (R (R Z4850 u8 8) u72 72) u96 96)⟩,⟨(R u79 Z551 79),Z1974,(R Z3235 u64 64),(R Z5417 u20 20)⟩,⟨Z1035,(R u109 Z2323 109),Z3756,(R Z6496 u98 98)⟩,⟨Z1357,(R u113 Z2605 113),Z4688,Z7543⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1413,Z2742,(R (R (R Z4790 u8 8) u20 20) u72 72)⟩,⟨Z283,Z1815,(R Z2996 u124 124),(R (R (R Z4877 u8 8) u72 72) u103 103)⟩,⟨(R u80 (R u79 Z758 79) 80),(R u109 Z2116 109),Z3357,Z6020⟩,⟨Z1146,(R u45 Z2396 45),Z3868,Z6588⟩⟩,⟨⟨(R u1 Z45 1),(R u93 Z1490 93),Z2778,(R (R Z4813 u8 8) u72 72)⟩,⟨(R u1 Z408 1),(R u44 Z1833 44),(R Z3050 u124 124),(R (R (R Z5077 u20 20) u78 78) u96 96)⟩,⟨Z928,(R u44 Z2197 44),Z3498,Z6136⟩,⟨Z1200,(R u113 Z2521 113),(R (R Z4003 u8 8) u72 72),Z6680⟩⟩,⟨⟨(R u1 Z103 1),(R u93 Z1533 93),(R u120 Z2871 120),(R (R (R Z4833 u8 8) u72 72) u112 112)⟩,⟨(R Z536 u12 12),(R u109 Z1906 109),(R u109 (R u93 Z3147 93) 109),(R Z5373 u20 20)⟩,⟨Z985,(R u60 (R u44 Z2250 44) 60),Z3637,Z6280⟩,⟨Z1335,Z2575,(R Z4288 u20 20),Z7165⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R u49 (R u1 Z1669 1) 49),(R u113 Z2934 113),(R (R (R (R Z4854 u8 8) u72 72) u96 96) u112 112)⟩,⟨(R u79 Z557 79),Z1982,Z3260,Z5526⟩,⟨(R Z1041 u88 88),(R u45 Z2331 45),Z3763,Z6516⟩,⟨Z1368,(R u113 Z2615 113),(R (R (R Z4754 u8 8) u72 72) u78 78),Z7625⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1441,(R u120 Z2763 120),(R (R (R (R Z4794 u8 8) u20 20) u72 72) u112 112)⟩,⟨(R Z296 u72 72),(R u44 Z1820 44),Z3015,(R (R Z4883 u8 8) u72 72)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2146,Z3384,Z6052⟩,⟨(R u24 Z1152 24),(R (R Z2459 u16 16) u64 64),Z3876,Z6608⟩⟩,⟨⟨(R u65 Z67 65),(R u93 Z1497 93),Z2807,(R (R (R Z4818 u8 8) u72 72) u103 103)⟩,⟨Z478,Z1850,(R u60 Z3056 60),(R Z5163 u78 78)⟩,⟨Z932,Z2229,Z3547,Z6204⟩,⟨(R u29 Z1255 29),(R u49 Z2525 49),(R (R Z4016 u8 8) u72 72),(R Z6688 u64 64)⟩⟩,⟨⟨(R u65 Z117 65),(R u29 Z1554 29),(R u120 Z2878 120),(R (R Z4840 u8 8) u72 72)⟩,⟨(R u76 Z541 76),Z1936,(R Z3182 u64 64),(R Z5380 u20 20)⟩,⟨Z1018,(R u109 Z2313 109),Z3644,(R Z6412 u98 98)⟩,⟨Z1344,(R u49 Z2587 49),Z4476,Z7390⟩⟩,⟨⟨(R u76 Z181 76),(R u113 (R u65 Z1705 65) 113),(R u60 Z2958 60),(R (R (R Z4860 u8 8) u72 72) u103 103)⟩,⟨(R u80 (R u76 Z596 76) 80),Z1989,(R (R (R Z3313 u96 96) u112 112) u124 124),Z5666⟩,⟨(R u93 Z1082 93),(R u45 Z2335 45),Z3794,(R Z6532 u64 64)⟩,⟨Z1377,(R (R Z2651 u20 20) u56 56),(R (R (R Z4758 u8 8) u72 72) u78 78),Z7789⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1461 u96 96) u124 124),Z2770,(R (R Z4801 u8 8) u72 72)⟩,⟨Z300,Z1825,Z3041,(R (R (R Z4889 u8 8) u72 72) u112 112)⟩,⟨Z883,Z2156,Z3427,Z6072⟩,⟨Z1167,(R u49 Z2505 49),Z3881,Z6624⟩⟩,⟨⟨(R u1 Z89 1),(R u29 Z1503 29),(R u120 Z2818 120),(R (R Z4824 u8 8) u72 72)⟩,⟨(R u76 Z489 76),(R (R Z1865 u98 98) u108 108),(R u60 (R u44 Z3066 44) 60),(R Z5330 u20 20)⟩,⟨(R Z959 u20 20),(R Z2237 u108 108),Z3613,Z6224⟩,⟨(R u93 Z1292 93),(R u49 Z2530 49),(R (R (R Z4030 u8 8) u72 72) u112 112),(R Z6712 u64 64)⟩⟩,⟨⟨(R u65 Z127 65),(R u29 Z1568 29),(R u120 (R Z2889 u88 88) 120),(R (R (R Z4844 u8 8) u72 72) u112 112)⟩,⟨(R u76 Z546 76),Z1948,Z3208,(R Z5384 u20 20)⟩,⟨Z1025,(R u109 Z2318 109),Z3675,Z6432⟩,⟨Z1353,(R u49 Z2591 49),Z4568,Z7531⟩⟩,⟨⟨(R u1 Z195 1),Z1736,Z2978,(R (R Z4867 u8 8) u72 72)⟩,⟨(R u80 (R u76 Z603 76) 80),Z2030,Z3325,Z5980⟩,⟨Z1105,(R u45 Z2339 45),Z3816,(R Z6552 u98 98)⟩,⟨Z1396,(R u120 Z2673 120),(R (R (R Z4762 u8 8) u72 72) u78 78),Z7846⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1410,(R u113 Z2720 113),(R (R (R Z4785 u8 8) u20 20) u72 72)⟩,⟨Z247,Z1799,Z2992,(R (R Z4874 u8 8) u72 72)⟩,⟨(R Z694 u16 16),(R u45 Z2084 45),Z3351,Z6008⟩,⟨(R Z1143 u88 88),(R u45 Z2384 45),Z3860,Z6572⟩⟩,⟨⟨(R u1 Z41 1),(R u93 Z1486 93),(R u120 Z2775 120),(R (R Z4807 u8 8) u72 72)⟩,⟨(R u79 Z343 79),Z1830,(R Z3047 u124 124),(R (R Z4903 u8 8) u72 72)⟩,⟨Z923,(R Z2187 u98 98),Z3488,(R Z6100 u64 64)⟩,⟨(R Z1197 u88 88),(R u113 Z2513 113),(R (R (R Z3980 u8 8) u72 72) u78 78),Z6668⟩⟩,⟨⟨(R u1 Z100 1),(R u29 Z1509 29),(R Z2839 u103 103),(R (R (R Z4830 u8 8) u72 72) u103 103)⟩,⟨Z512,(R (R Z1870 u98 98) u108 108),(R u45 (R u29 Z3115 29) 45),(R Z5343 u20 20)⟩,⟨Z979,(R u60 (R u44 Z2245 44) 60),Z3632,Z6264⟩,⟨Z1321,(R u113 Z2553 113),(R Z4276 u20 20),Z6876⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R u93 Z1594 93),(R u113 Z2921 113),(R (R (R (R Z4851 u8 8) u72 72) u96 96) u103 103)⟩,⟨Z554,(R Z1975 u98 98),Z3242,(R Z5432 u96 96)⟩,⟨(R Z1036 u88 88),(R u109 Z2325 109),Z3758,Z6500⟩,⟨Z1358,(R u113 Z2612 113),Z4692,Z7544⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1414,Z2754,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103)⟩,⟨Z292,(R Z1817 u103 103),Z2999,(R (R (R (R Z4878 u8 8) u72 72) u103 103) u112 112)⟩,⟨(R u79 (R Z776 u77 77) 79),(R u109 Z2121 109),Z3359,Z6024⟩,⟨(R Z1147 u88 88),(R u109 Z2420 109),Z3873,Z6592⟩⟩,⟨⟨(R u65 Z62 65),(R u93 Z1492 93),Z2780,(R (R (R Z4815 u8 8) u72 72) u96 96)⟩,⟨(R u65 Z434 65),Z1834,Z3051,(R Z5100 u78 78)⟩,⟨Z929,(R u44 Z2198 44),Z3503,Z6148⟩,⟨(R u24 Z1203 24),Z2522,(R (R (R Z4008 u8 8) u72 72) u96 96),Z6681⟩⟩,⟨⟨(R u1 Z104 1),(R u93 Z1535 93),(R u120 Z2872 120),(R (R Z4836 u8 8) u72 72)⟩,⟨(R (R Z537 u12 12) u15 15),(R u109 Z1917 109),(R u109 (R u93 Z3150 93) 109),(R (R Z5374 u20 20) u103 103)⟩,⟨Z986,(R u60 (R u44 Z2254 44) 60),Z3639,Z6284⟩,⟨Z1337,(R u49 Z2576 49),(R Z4308 u20 20),Z7207⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R u49 (R u1 Z1675 1) 49),Z2942,(R (R (R Z4857 u8 8) u72 72) u96 96)⟩,⟨(R u80 (R u76 Z592 76) 80),Z1983,Z3261,(R Z5527 u112 112)⟩,⟨(R u93 Z1070 93),(R u45 Z2332 45),Z3764,Z6520⟩,⟨Z1369,(R u113 Z2616 113),(R (R (R Z4755 u8 8) u72 72) u78 78),Z7725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u76 Z1442 76),(R u120 Z2764 120),(R (R (R Z4797 u8 8) u20 20) u72 72)⟩,⟨(R (R Z297 u72 72) u78 78),Z1821,Z3018,(R (R (R Z4884 u8 8) u72 72) u112 112)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u44 Z2150 44),Z3413,Z6060⟩,⟨(R u24 Z1154 24),(R u49 Z2490 49),Z3878,Z6612⟩⟩,⟨⟨(R u65 Z69 65),(R u93 (R Z1499 u77 77) 93),(R Z2809 u56 56),(R (R Z4819 u8 8) u72 72)⟩,⟨(R Z480 u12 12),Z1851,(R u60 (R u44 Z3060 44) 60),(R Z5315 u20 20)⟩,⟨Z933,Z2232,Z3566,Z6212⟩,⟨(R u93 Z1281 93),(R u49 Z2526 49),(R (R (R Z4020 u8 8) u72 72) u103 103),Z6692⟩⟩,⟨⟨(R u65 Z118 65),(R u29 Z1555 29),(R u120 Z2880 120),(R (R (R Z4841 u8 8) u72 72) u103 103)⟩,⟨(R u76 Z542 76),Z1937,Z3205,(R Z5381 u20 20)⟩,⟨Z1019,(R u109 Z2314 109),Z3647,Z6416⟩,⟨Z1347,(R u49 Z2588 49),Z4492,Z7493⟩⟩,⟨⟨(R u76 Z182 76),Z1733,(R u60 Z2959 60),(R (R Z4861 u8 8) u72 72)⟩,⟨(R u80 (R u76 Z597 76) 80),Z1994,Z3317,(R Z5753 u103 103)⟩,⟨(R u93 Z1083 93),(R u45 Z2336 45),Z3799,(R Z6536 u98 98)⟩,⟨Z1380,(R u120 Z2660 120),(R (R (R Z4759 u8 8) u72 72) u78 78),Z7810⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u29 Z1473 29),(R u120 Z2771 120),(R (R (R Z4802 u8 8) u72 72) u96 96)⟩,⟨(R (R Z321 u8 8) u15 15),(R u44 Z1826 44),Z3042,(R (R Z4892 u8 8) u72 72)⟩,⟨(R Z904 u20 20),(R (R Z2183 u98 98) u108 108),Z3451,Z6080⟩,⟨Z1190,(R u113 Z2506 113),Z3882,(R Z6628 u64 64)⟩⟩,⟨⟨(R u1 Z90 1),(R u29 Z1504 29),(R u120 Z2820 120),(R (R Z4826 u8 8) u72 72)⟩,⟨(R u76 Z499 76),(R (R Z1866 u98 98) u108 108),(R u60 Z3067 60),(R Z5338 u20 20)⟩,⟨(R Z960 u20 20),(R Z2238 u108 108),Z3614,Z6244⟩,⟨(R u93 Z1293 93),(R u49 Z2532 49),(R (R (R Z4032 u8 8) u72 72) u112 112),Z6798⟩⟩,⟨⟨(R u65 Z128 65),(R u93 Z1590 93),(R u120 (R Z2890 u88 88) 120),(R (R Z4847 u8 8) u72 72)⟩,⟨(R u76 Z547 76),(R Z1971 u98 98),Z3209,(R Z5388 u20 20)⟩,⟨Z1029,(R u109 Z2319 109),Z3680,Z6440⟩,⟨Z1354,(R u113 Z2602 113),Z4588,Z7540⟩⟩,⟨⟨(R u65 Z221 65),Z1765,Z2979,(R (R (R Z4868 u8 8) u72 72) u103 103)⟩,⟨(R u76 Z605 76),Z2032,Z3333,Z5988⟩,⟨(R u24 Z1107 24),(R u109 Z2360 109),Z3823,(R Z6556 u98 98)⟩,⟨Z1406,(R Z2678 u124 124),(R (R (R (R Z4763 u8 8) u72 72) u78 78) u112 112),(R Z7848 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15328 ok15328)
