import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s27983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 828746454143238280) (lf 10201464856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047702584) (lf 1071931486360158216) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564549)) (node (node (lf 9739988966106397196292) (lf 107212987432990) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 94568603549726) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 7305793433487435923464) (lf 57730333745161) (lf 57730333745161)) (lf 130307833036972)) (node (node (lf 9961448974183116652550) (lf 963880284506996808) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11142328850567594819598) (lf 963864884029161516) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750395977) (lf 792724803948953622) (lf 53331750395977) (lf 53331750395977)) (lf 1007723)) (node (node (lf 117108525703317) (lf 810727102059282448) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 963869283820683316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348761) (lf 16375513176) (lf 53332287348761) (lf 53332287348761)) (lf 3522861))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 990878240020267148) (lf 7822194192156302082076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115941660810297348) (lf 13154607172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986815079)) (node (node (lf 13490069641) (lf 918828892922937388) (lf 13490069641) (lf 13490069641)) (node (lf 15637881009) (lf 98966650126366) (lf 15637881009) (lf 15637881009)) (node (lf 1679563) (lf 91268860657676) (lf 1679563) (lf 1679563)) (lf 1657386792662171752)) (node (node (lf 11745353871) (lf 14228676692) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 11543511084) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 129753378816036) (lf 1728595) (lf 1728595)) (lf 3514795)) (node (node (lf 47830836387863) (lf 117657408552976) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 963870382258569270) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608356753915930) (lf 891820490170613828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375425))) (node (node (node (lf 11074084997) (lf 878301993096364056) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 98966515908636) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1062950675384467512) (lf 1630279) (lf 1630279)) (lf 9076870068535266164902)) (node (node (lf 24740957888517) (lf 963865988708352046) (lf 24740957888517) (lf 24740957888517)) (node (lf 15772016811) (lf 109961766567966) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 11812323342) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16443662517)) (node (node (lf 114908697043081) (lf 6641512492847125954576) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864357) (lf 918829987938271278) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 15570698344) (lf 134704470319301) (lf 134704470319301)) (lf 3178773)) (node (node (lf 118209782145171) (lf 6715389545532692463640) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 116554675683392) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 936849883469054008) (lf 14832738461) (lf 14832738461)) (lf 3490125))) (node (node (node (lf 2617434119) (lf 783715955829489692) (lf 2617434119) (lf 2617434119)) (node (lf 99517413499013) (lf 918820093407363100) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 101164197019656) (lf 40136939708425) (lf 40136939708425)) (lf 15906726091)) (node (node (lf 112711552868493) (lf 107214598045750) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812916909) (lf 95669054717996) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854107422429315212) (lf 114359142055956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023655)) (node (node (lf 46731190509587) (lf 7379409277394614468624) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772698647) (lf 918833285130879028) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 129755526299716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522847)) (node (node (lf 48932092846103) (lf 963853888912883736) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058205) (lf 13422559304) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 1071971067906162768) (lf 1990885) (lf 1990885)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 253979) (lf 6715326497336932417564) (lf 253979) (lf 253979)) (node (lf 175926223011896) (lf 10403037198) (lf 175926223011896) (lf 175926223011896)) (lf 16443580645)) (node (node (lf 9740205143287027277830) (lf 963877533244899358) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11208532105) (lf 7822203200455068467230) (lf 11208532105) (lf 11208532105)) (node (lf 128106595147913) (lf 8707745983091911983112) (lf 128106595147913) (lf 128106595147913)) (lf 62129856929839)) (node (node (lf 87420906365063) (lf 954875276826345539) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 900814490990870572) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395921) (lf 96767090294806) (lf 53331750395921) (lf 53331750395921)) (lf 16510730430)) (node (node (lf 99516339626117) (lf 918813493921579024) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 12080513076) (lf 1515577) (lf 1515577)) (node (lf 48933972287513) (lf 134156257230956) (lf 48933972287513) (lf 48933972287513)) (lf 3391797))) (node (node (node (lf 872488965) (lf 963849490866397200) (lf 872488965) (lf 872488965)) (node (lf 1302559) (lf 6715398554930970476572) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 1269848) (lf 125908377215173) (lf 125908377215173)) (lf 7986798663)) (node (node (lf 9597722763) (lf 94568939651116) (lf 9597722763) (lf 9597722763)) (node (lf 1044936280432230564) (lf 819742000042917918) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663115) (lf 108861046964236) (lf 1663115) (lf 1663115)) (lf 7986913395)) (node (node (lf 44531361898509) (lf 14362632278) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282405043) (lf 819750793988456494) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 101166210285606) (lf 16309199059) (lf 16309199059)) (lf 3227913)) (node (node (lf 84023517546404981246148614) (lf 7379400274593406222360) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516157) (lf 12214730806) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1107993272284790852) (lf 1728715) (lf 1728715)) (lf 3506497))) (node (node (node (lf 13221601413) (lf 918823944382414872) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 900805692213428252) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 129750627352664) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13282160193960349040712)) (node (node (lf 81000834017446539126980612) (lf 11677491246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59927477723173) (lf 112160789856286) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510062301381) (lf 114358739402766) (lf 121510062301381) (lf 121510062301381)) (lf 134705544077493)) (node (node (lf 936828446616682632) (lf 7822104113566684741648) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593337380) (lf 954858784957300782) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 108863999754296) (lf 134704470204565) (lf 134704470204565)) (lf 3424537)) (node (node (lf 118209782145159) (lf 7895990173451506008088) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 117655261069376) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 8560181070686570725444) (lf 6376054815) (lf 6376054815)) (lf 3424597))) (node (node (node (lf 10134560903) (lf 89620667432988) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 963856089681149980) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 9127526408) (lf 57730333745223) (lf 57730333745223)) (lf 1941613)) (node (node (lf 112711552966797) (lf 12214362166) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 7527082324569524437036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027382927) (lf 134150351650836) (lf 14027382927) (lf 14027382927)) (lf 16577781943)) (node (node (lf 29139004465157) (lf 6715389541134645952528) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 12080119860) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 127556637229126) (lf 135804116164807) (lf 135804116164807)) (lf 3260709)) (node (node (lf 48932092846089) (lf 7822320290746845429784) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592303) (lf 116561923440716) (lf 4362592303) (lf 4362592303)) (lf 1892515) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 1269899) (lf 7822131141761518780444) (lf 1269899) (lf 1269899)) (node (lf 680003) (lf 1062930884175167508) (lf 680003) (lf 680003)) (lf 15906676933)) (node (node (lf 10268778631) (lf 10940039198) (lf 10268778631) (lf 10268778631)) (node (lf 15637815463) (lf 95668115193886) (lf 15637815463) (lf 15637815463)) (node (lf 1044949476249747652) (lf 8560226073697495678984) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16040943791)) (node (node (lf 10671497359) (lf 112163273179212) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715651726) (lf 918828889500385324) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843385361) (lf 8707908120375079010326) (lf 62127843385361) (lf 62127843385361)) (lf 3219847)) (node (node (lf 6641530511650192507012) (lf 7527172381168909221904) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 7527172402059630149686) (lf 35737953542169) (lf 35737953542169)) (node (lf 778333) (lf 828759099599945766) (lf 778333) (lf 778333)) (lf 3178809))) (node (node (node (lf 1409392645) (lf 10939924496) (lf 1409392645) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 783712104586002460) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747289221) (lf 16375832692) (lf 117111747289221) (lf 117111747289221)) (lf 16577798375)) (node (node (lf 13624270987) (lf 810743601377476654) (lf 13624270987) (lf 13624270987)) (node (lf 1044936280432214152) (lf 918821190502973470) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 59928820162629) (lf 129751768203276) (lf 59928820162629) (lf 59928820162629)) (lf 16309182643)) (node (node (lf 1225023080250851336) (lf 1335392) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16308953267) (lf 100067235512366) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 129753513033766) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3244301)) (node (node (lf 87421443301511) (lf 6715326495137909162008) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 109958679560256) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 114361021169744) (lf 1810525) (lf 1810525)) (lf 3342661))) (node (node (node (lf 1105927) (lf 89620398997528) (lf 1105927) (lf 1105927)) (node (lf 10773348923200854310916) (lf 85769423683612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118210990497927) (lf 78074452492296) (lf 118210990497927) (lf 118210990497927)) (lf 15638257865)) (node (node (lf 95118293049483) (lf 900818886352863267) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532857727317475340) (lf 963857188119035934) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323533) (lf 130851414065166) (lf 130306155323533) (lf 130306155323533)) (lf 65427854778423)) (node (node (lf 1543675923) (lf 6346382602065745772560) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 117659421818926) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 129754720993336) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3440925)) (node (node (lf 7896026202252887867526) (lf 7527082313574408159256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 917568) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 1044942872669519940) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277145))) (node (node (node (lf 11208351879) (lf 10469531676) (lf 11208351879) (lf 11208351879)) (node (lf 10847144912193109418018) (lf 6420241643651337650206) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729796874309) (lf 135249057988616) (lf 57729796874309) (lf 57729796874309)) (lf 62129722662957)) (node (node (lf 7527046286980976582794) (lf 10939531328) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 98967589650476) (lf 1433647) (lf 1433647)) (node (lf 16040681615) (lf 107762206408726) (lf 16040681615) (lf 16040681615)) (lf 16577896681)) (node (node (lf 86321931657363) (lf 7822194185559232315408) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104703966975552176150) (lf 109963242962996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135254360342726) (lf 127557308317776) (lf 135254360342726) (lf 135254360342726)) (lf 3211559)) (node (node (lf 10330573028832560988168) (lf 918817894384107544) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228243487) (lf 13691125836) (lf 4228243487) (lf 4228243487)) (lf 1990819) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 10478164998020038606868) (lf 6641602571436743295004) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1728707) (lf 1441947) (lf 1728707) (lf 1728707)) (lf 15369543845)) (node (node (lf 10268778629) (lf 810742494416699427) (lf 10268778629) (lf 10268778629)) (node (lf 11879620745) (lf 7822230222052832739358) (lf 11879620745) (lf 11879620745)) (node (lf 1044949476249731208) (lf 78074720927756) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 62129856946281)) (node (node (lf 11745222795) (lf 963886881576763476) (lf 11745222795) (lf 11745222795)) (node (lf 97318524526737) (lf 116559775957036) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027432081) (lf 101166076067876) (lf 14027432081) (lf 14027432081)) (lf 3326211)) (node (node (lf 7822230220957683957892) (lf 918813496337596432) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 918834387058524214) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 891813893100847160) (lf 778315) (lf 778315)) (lf 3440955))) (node (node (node (lf 4630683653) (lf 878288798956634136) (lf 4630683653) (lf 4630683653)) (node (lf 104464276209806) (lf 7527082315773431414812) (lf 104464276209806) (lf 104464276209806)) (node (lf 7822338331541218279556) (lf 1062939680268189732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015)) (node (node (lf 42333143932939) (lf 95668450885678) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745468587) (lf 10603724830) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 81373390077966) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 64328208916533)) (node (node (lf 114908697059469) (lf 917571) (lf 114908697059469) (lf 114908697059469)) (node (lf 29140480991253) (lf 95665028333614) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 13154779204) (lf 48933972254741) (lf 48933972254741)) (lf 3375377)) (node (node (lf 118207768879239) (lf 711652310450946072) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 112156629106752) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 129754184122456) (lf 6241820701) (lf 6241820701)) (lf 3293511))) (node (node (node (lf 4764803079) (lf 13087473688) (lf 4764803079) (lf 4764803079)) (node (lf 15369347237) (lf 900805694897848348) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 8707538817509052563464) (lf 1646665) (lf 1646665)) (lf 1908937)) (node (node (lf 95117487743109) (lf 12080930868) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 10603986974) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 91269397528596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1684411688424226870)) (node (node (lf 14161436819) (lf 7822122127965194256400) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 819754094670823476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 108864805060676) (lf 65426915254343) (lf 65426915254343)) (lf 3359007)) (node (node (lf 31337759301653) (lf 819738701508034584) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 112163608428616) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 1044943972181147718) (lf 942183) (lf 942183)) (lf 3539291))) (node (node (node (lf 13356032135) (lf 810737553727979550) (lf 13356032135) (lf 13356032135)) (node (lf 11745419399) (lf 7379472335485979164702) (lf 11745419399) (lf 11745419399)) (node (lf 57729259970569) (lf 936845488643768328) (lf 57729259970569) (lf 57729259970569)) (lf 130307497500845)) (node (node (lf 25840603766799) (lf 548928) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142112669538808283150) (lf 100067101294636) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130855844003982) (lf 127553416003606) (lf 130855844003982) (lf 130855844003982)) (lf 2007225)) (node (node (lf 117108525670547) (lf 783705504295010320) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 918833287546896436) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 135253889826896) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3375405)) (node (node (lf 101715094462601) (lf 963853889584152600) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819226783) (lf 14362083414) (lf 12819226783) (lf 12819226783)) (lf 7852597349) (lf 3359083))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 101165338640520) (lf 6346391615862070296604) (lf 101165338640520) (lf 101165338640520)) (node (lf 1441187619047702584) (lf 10403020812) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564517)) (node (node (lf 79791760533807327459983364) (lf 900809546275553310) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 6715398556030482104350) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 7674728314962298044424) (lf 114912455614661) (lf 114912455614661)) (lf 1067481769849749676)) (node (node (lf 87420906365067) (lf 13423108168) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015240155303) (lf 94565516705836) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418185) (lf 8707610882799672016918) (lf 62127843418185) (lf 62127843418185)) (lf 2023663)) (node (node (lf 99516071190661) (lf 98965710602256) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 117659824472116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106505241) (lf 16509747288) (lf 48934106505241) (lf 48934106505241)) (lf 3359023))) (node (node (node (lf 1335443) (lf 819744752043212816) (lf 1335443) (lf 1335443)) (node (lf 990895282651873428) (lf 7895981168451274506268) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747322053) (lf 13959299099) (lf 117111747322053) (lf 117111747322053)) (lf 7047274567)) (node (node (lf 13490135177) (lf 94568939520044) (lf 13490135177) (lf 13490135177)) (node (lf 15637815433) (lf 819741997895434270) (lf 15637815433) (lf 15637815433)) (node (lf 15772262603) (lf 11812306956) (lf 15772262603) (lf 15772262603)) (lf 1657386792662171728)) (node (node (lf 6420178585566483398790) (lf 117658683703382) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 11543642156) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 134151425392676) (lf 5839167571) (lf 5839167571)) (lf 3547567)) (node (node (lf 47832447000599) (lf 9664462864) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515701) (lf 117659958689846) (lf 1515701) (lf 1515701)) (node (lf 1810643) (lf 936856486444400708) (lf 1810643) (lf 1810643)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 89620398735384) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 819740898383806492) (lf 1351843) (lf 1351843)) (node (lf 12027736550504451858498) (lf 936856485035114564) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1908841)) (node (node (lf 42333143932933) (lf 95668451147822) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 7822338308443889827870) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 101164599672846) (lf 114912724082885) (lf 114912724082885)) (lf 16443547861)) (node (node (lf 114910844559501) (lf 684626312492679184) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325524299813) (lf 918829989012013102) (lf 64325524299813) (lf 64325524299813)) (node (lf 117112149942421) (lf 15839133804) (lf 117112149942421) (lf 117112149942421)) (lf 3277077)) (node (node (lf 100615985488007) (lf 94568200896536) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 116555749425216) (lf 1548443) (lf 1548443)) (node (lf 121510263619740) (lf 8707800052675719594040) (lf 121510263619740) (lf 121510263619740)) (lf 3539277))) (node (node (node (lf 4764917767) (lf 819744752848519196) (lf 4764917767) (lf 4764917767)) (node (lf 125906229502117) (lf 112160655638556) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 107761266884616) (lf 48933703852103) (lf 48933703852103)) (lf 16040943819)) (node (node (lf 95118293049477) (lf 963877534855512118) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 6715425585324827770924) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 9932832788) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023639)) (node (node (lf 29139004497941) (lf 7822131135164449013776) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 963869282075672628) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 135253084520516) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3178789)) (node (node (lf 31337759285257) (lf 83569326686232) (lf 31337759285257) (lf 31337759285257)) (node (lf 12684992669) (lf 13422690376) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 1107999865461997648) (lf 1876131) (lf 1876131)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3162487) (lf 1106053) (lf 1106053)) (node (lf 1286299) (lf 711654507326717980) (lf 1286299) (lf 1286299)) (node (lf 565315) (lf 10403086356) (lf 565315) (lf 565315)) (lf 15638241477)) (node (node (lf 9740205143287027277828) (lf 89620801650718) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637733541) (lf 7895990176750040891422) (lf 15637733541) (lf 15637733541)) (node (lf 128107132035269) (lf 7674737322161552801800) (lf 128107132035269) (lf 128107132035269)) (lf 1648378493627318318)) (node (node (lf 96216999387271) (lf 963882483530252364) (lf 96216999387271) (lf 96216999387271)) (node (lf 7010555477762724118670) (lf 109962706092076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418129) (lf 1062946279149895702) (lf 62127843418129) (lf 62127843418129)) (lf 3162371)) (node (node (lf 117108525670533) (lf 954842291477413904) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 918834384642506806) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287234073) (lf 135255768875116) (lf 53332287234073) (lf 53332287234073)) (lf 3359031))) (node (node (node (lf 1409359877) (lf 963877532305375248) (lf 1409359877) (lf 1409359877)) (node (lf 10551816850382935736334) (lf 783712101364776988) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 117111478853765) (lf 1007704) (lf 117111478853765) (lf 117111478853765)) (lf 7986798631)) (node (node (lf 11476770955) (lf 11544059948) (lf 11476770955) (lf 11476770955)) (node (lf 1044931881714614408) (lf 819742001116659742) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1679437) (lf 114358605185036) (lf 1679437) (lf 1679437)) (lf 111830139851395719213236274)) (node (node (lf 44531361898505) (lf 14362001475) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170899) (lf 7379517380278345973806) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 108862791794726) (lf 14295916691) (lf 14295916691)) (lf 3293449)) (node (node (lf 87421443301523) (lf 7895909108658213191704) (lf 87421443301523) (lf 87421443301523)) (node (lf 499755) (lf 918844280247222336) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 108863463030854) (lf 1728667) (lf 1728667)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 918841536568459288) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 954848888547180572) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 1062977063663534184) (lf 14430052551) (lf 14430052551)) (lf 1621353597059760200)) (node (node (lf 86321394720907) (lf 819754099167117364) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 7896161313535881281566) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 9530179598) (lf 130306155323589) (lf 130306155323589)) (lf 1103514964915290292)) (node (node (lf 7674638247921714299016) (lf 684626315713904656) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93091568025198314593337364) (lf 954858786031042606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364932) (lf 114361557975096) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3490073)) (node (node (lf 6715326495144419672198) (lf 95667712540696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466539) (lf 14362001472) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 8707755023276515573828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359063))) (node (node (node (lf 11208302727) (lf 85769423446044) (lf 11208302727) (lf 11208302727)) (node (lf 30239724199943) (lf 117658213859356) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964745) (lf 127552476479496) (lf 48933166964745) (lf 48933166964745)) (lf 62129722712141)) (node (node (lf 6346382602072256233604) (lf 13087719478) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 7822230229749414133804) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730767) (lf 135249863294996) (lf 16040730767) (lf 16040730767)) (lf 16577650871)) (node (node (lf 46731190509573) (lf 774698305040252944) (lf 46731190509573) (lf 46731190509573)) (node (lf 93694038668630720082395158) (lf 7527172400960118521908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 129755660517446) (lf 118211661586583) (lf 118211661586583)) (lf 3309861)) (node (node (lf 10330428896601853558792) (lf 900803495874592792) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592287) (lf 963882477960216652) (lf 4362592287) (lf 4362592287)) (lf 1990891) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3277175) (lf 1597573) (lf 1597573)) (node (lf 1286173) (lf 7895918118056491204636) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 85222218203158) (lf 1614019) (lf 1614019)) (lf 15906676901)) (node (node (lf 110511187370119) (lf 10603749406) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637880999) (lf 6715425577628246376478) (lf 15637880999) (lf 15637880999)) (node (lf 936859236700815496) (lf 8707800026287440527368) (lf 936859236700815496) (lf 936859236700815496)) (lf 1958119)) (node (node (lf 11745239183) (lf 13691543628) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715618958) (lf 112161729380396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192721) (lf 9003074039953478221846) (lf 62128917192721) (lf 62128917192721)) (lf 3227907)) (node (node (lf 7822122132367603810436) (lf 900799097828081680) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405154423445291032) (lf 900819988549009462) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761931) (lf 936845490657034278) (lf 761931) (lf 761931)) (lf 3211577))) (node (node (node (lf 2483134469) (lf 9664225296) (lf 2483134469) (lf 2483134469)) (node (lf 855771350710796430) (lf 95667980976156) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125907840311429) (lf 16509747227) (lf 125907840311429) (lf 125907840311429)) (lf 15638257863)) (node (node (lf 7453250302387237781643) (lf 878300895061114926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 954849988058808350) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 134149814779916) (lf 44535388872717) (lf 44535388872717)) (lf 1108019665060905138)) (node (node (lf 1225023080250834952) (lf 786499) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8929043885775664726162) (lf 918829986595995694) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 130853024677926) (lf 1744981) (lf 1744981)) (lf 3162383)) (node (node (lf 100615985504407) (lf 711652308303462424) (lf 100615985504407) (lf 100615985504407)) (node (lf 516139) (lf 13422362688) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 1062963873080770640) (lf 6510321749) (lf 6510321749)) (lf 3162439))) (node (node (node (lf 1006706695) (lf 107212585173016) (lf 1006706695) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 10469507100) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503909063) (lf 81372987424776) (lf 15503909063) (lf 15503909063)) (lf 1908967)) (node (node (lf 112710479093899) (lf 918833290969448500) (lf 112710479093899) (lf 112710479093899)) (node (lf 11068532865973856059404) (lf 963857189192777758) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306960629957) (lf 135249460641806) (lf 130306960629957) (lf 130306960629957)) (lf 1684411689229664342)) (node (node (lf 10134659219) (lf 6420169578360718196752) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 95665028595758) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 130854232637496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3473693)) (node (node (lf 7896026205551489900678) (lf 810731502253277208) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575925) (lf 7822338331533634011208) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315920) (lf 1062957271447437380) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 13087506460) (lf 13355835527) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 6641602572536254922782) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 828759097586679816) (lf 44535120437257) (lf 44535120437257)) (lf 62129722466349)) (node (node (lf 7527046286980976582788) (lf 10939662400) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 25841409253391) (lf 819749694476828716) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040648847) (lf 108861718052886) (lf 16040648847) (lf 16040648847)) (lf 2023657)) (node (node (lf 99516071190675) (lf 774698308261478416) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 7822338320538517733428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211594469526) (lf 129756331606096) (lf 118211594469526) (lf 118211594469526)) (lf 3227943)) (node (node (lf 10330573028832560971784) (lf 112160387203096) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819292335) (lf 117661971955796) (lf 12819292335) (lf 12819292335)) (lf 8929278100447367282850) (lf 3260777)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 10478164998020038606860) (lf 6715389547731715719196) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 1441915) (lf 1613893) (lf 1613893)) (lf 9003074085041038983332)) (node (node (lf 110511187370117) (lf 810742501865848876) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637815461) (lf 7896017198347805163550) (lf 15637815461) (lf 15637815461)) (node (lf 1663051) (lf 81373255860236) (lf 1663051) (lf 1663051)) (lf 62129856946257)) (node (node (lf 96217938911367) (lf 116561319690324) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702673) (lf 963864885774172204) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 108862657576996) (lf 14027399313) (lf 14027399313)) (lf 3350935)) (node (node (lf 7822230220957885309060) (lf 112159850332176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639129) (lf 112162400469046) (lf 12416639129) (lf 12416639129)) (node (lf 1007711) (lf 936849889374634040) (lf 1007711) (lf 1007711)) (lf 3473723))) (node (node (node (lf 4630814725) (lf 810737553325326360) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 7822230220953321111580) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 1062940779779817510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781959)) (node (node (lf 24740957921293) (lf 107214061174830) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234443) (lf 7527172388865490616350) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 82472901722126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1675403390463279188)) (node (node (lf 97316511015049) (lf 1597552) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987412517) (lf 11677466670) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610133) (lf 13288996934) (lf 64327403610133) (lf 64327403610133)) (lf 3408145)) (node (node (lf 118209782161559) (lf 711652311524687896) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178124558540946620442) (lf 112157702848576) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 135251742343256) (lf 6241755165) (lf 6241755165)) (lf 3342663))) (node (node (node (lf 1543626759) (lf 734173611149213724) (lf 1543626759) (lf 1543626759)) (node (lf 12148056197) (lf 109961632350236) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453701) (lf 90169080578056) (lf 44535120453701) (lf 44535120453701)) (lf 7449976939)) (node (node (lf 112709673787525) (lf 12080144436) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 10604118046) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 11812372500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023667)) (node (node (lf 7748434236364146507923) (lf 85771570872336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 819754095744565300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 114362363281476) (lf 48934106488855) (lf 48934106488855)) (lf 3408159)) (node (node (lf 48929945346069) (lf 100065759117336) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074909) (lf 954873079682203720) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 1062958370959065158) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163))) (node (node (node (lf 1122313) (lf 878300893987373086) (lf 1122313) (lf 1122313)) (node (lf 12282290311) (lf 7527046288075924013086) (lf 12282290311) (lf 12282290311)) (node (lf 57730333810761) (lf 96766150770696) (lf 57730333810761) (lf 57730333810761)) (lf 130307833233612)) (node (node (lf 25840603750411) (lf 1597504) (lf 25840603750411) (lf 25840603750411)) (node (lf 11142328850567594852390) (lf 900814488306450476) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130855843971214) (lf 130851950936086) (lf 130855843971214) (lf 130855843971214)) (lf 1908921)) (node (node (lf 117110136283283) (lf 7822203192758487072784) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968320663) (lf 112162266251316) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 15570108504) (lf 53332287348821) (lf 53332287348821)) (lf 3391789)) (node (node (lf 828746454143238280) (lf 117657945423896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564847) (lf 14362214486) (lf 1564847) (lf 1564847)) (lf 7047258181) (lf 3244399))))) (node (node (node (node (node (lf 286727) (lf 3539315) (lf 286727) (lf 286727)) (node (lf 101165338624136) (lf 6420178592157042720796) (lf 101165338624136) (lf 101165338624136)) (node (lf 175926223028284) (lf 882790748511567884) (lf 175926223028284) (lf 175926223028284)) (lf 6778560549)) (node (node (lf 9740205138888510980100) (lf 918841536971112478) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 783713200876404766) (lf 11879637157) (lf 11879637157)) (node (lf 128106595147973) (lf 882780299661443080) (lf 128106595147973) (lf 128106595147973)) (lf 130307430383788)) (node (node (lf 96216999387275) (lf 13422362691) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524477583) (lf 11543248940) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388905489) (lf 828759098526203926) (lf 44535388905489) (lf 44535388905489)) (lf 2023615)) (node (node (lf 117108257235077) (lf 819734301314039824) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 98963563479092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 129757942218856) (lf 53332287332425) (lf 53332287332425)) (lf 3408175))) (node (node (node (lf 1597587) (lf 918841536031588368) (lf 1597587) (lf 1597587)) (node (lf 990895282651873420) (lf 774704905331245084) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125907840344261) (lf 13959913552) (lf 125907840344261) (lf 125907840344261)) (lf 7047274535)) (node (node (lf 7379382255801213173892) (lf 107213927219244) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637880969) (lf 7527091324072197799966) (lf 15637880969) (lf 15637880969)) (node (lf 13758980235) (lf 101164465455116) (lf 13758980235) (lf 13758980235)) (lf 1657386792662138960)) (node (node (lf 1187857) (lf 117655261069379) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 810743596881182766) (lf 3557187603) (lf 3557187603)) (node (lf 7718215763) (lf 135250937036836) (lf 7718215763) (lf 7718215763)) (lf 3178761)) (node (node (lf 30238650327059) (lf 9664593936) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416622745) (lf 100063075106870) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 107763951403076) (lf 1810635) (lf 1810635)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 107212584779800) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 819740900531290140) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 1062957272454234180) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 13282160193960349040712)) (node (node (lf 42334217805837) (lf 11677319203) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 7896125284738862252062) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 107761669537806) (lf 130305886871749) (lf 130305886871749)) (lf 16443547829)) (node (node (lf 114910844559497) (lf 7379382255796850196496) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987297813) (lf 112161863598126) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 16376004724) (lf 134705007206597) (lf 134705007206597)) (lf 3277079)) (node (node (lf 118208171532423) (lf 7379481339386699038744) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 14227767360) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 8707908139066776682552) (lf 6510338135) (lf 6510338135)) (lf 3178833))) (node (node (node (lf 4765048839) (lf 89620667170844) (lf 4765048839) (lf 4765048839)) (node (lf 125906229436549) (lf 954848890426392604) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 108860778528776) (lf 57729796874311) (lf 57729796874311)) (lf 16040943787)) (node (node (lf 112710479093893) (lf 100066497658934) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 810742495222071340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027415751) (lf 127553281785876) (lf 14027415751) (lf 14027415751)) (lf 2023607)) (node (node (lf 46731190542357) (lf 86871082516496) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 98962489475124) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 114362497499206) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195173)) (node (node (lf 48929945329673) (lf 83570400428056) (lf 48929945329673) (lf 48929945329673)) (node (lf 103915929829532) (lf 7896161338824648720460) (lf 103915929829532) (lf 103915929829532)) (node (lf 1925351) (lf 8707908152260916215888) (lf 1925351) (lf 1925351)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3211639) (lf 1138821) (lf 1138821)) (node (lf 1302683) (lf 7379409283991684235292) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 96766955577364) (lf 581699) (lf 581699)) (lf 15638241445)) (node (node (lf 84122371432583) (lf 107212987826206) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416589991) (lf 783713203023888414) (lf 12416589991) (lf 12416589991)) (node (lf 114912455598217) (lf 8707754990291166740488) (lf 114912455598217) (lf 114912455598217)) (lf 1958123)) (node (node (lf 9731956871) (lf 112161125564492) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959783715651750) (lf 7822338316140471222316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 1107982275423682582) (lf 62128917192777) (lf 62128917192777)) (lf 3187075)) (node (node (lf 117110136348821) (lf 79172353916944) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813337) (lf 100062001102902) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691760790363645214744) (lf 135255903092846) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3408183))) (node (node (node (lf 2483101701) (lf 89619862126608) (lf 2483101701) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 7822203199355556839452) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907571875973) (lf 15570526312) (lf 125907571875973) (lf 125907571875973)) (lf 6912794663)) (node (node (lf 13624254603) (lf 11543273516) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279761125512) (lf 100066161770526) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 42336231399437) (lf 9395961868) (lf 42336231399437) (lf 42336231399437)) (lf 16443662547)) (node (node (lf 44531361882121) (lf 14362894422) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308936883) (lf 819750796135940142) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 114360350015526) (lf 16309215443) (lf 16309215443)) (lf 3326217)) (node (node (lf 100615582834835) (lf 702645111196188696) (lf 100615582834835) (lf 100615582834835)) (node (lf 499739) (lf 954873077803057216) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 1062958375522631750) (lf 1663131) (lf 1663131)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 954870333587488792) (lf 13221666949) (lf 13221666949)) (node (lf 29140078338053) (lf 963856087936139292) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503794375) (lf 1099008059705819244) (lf 15503794375) (lf 15503794375)) (lf 1621357445551800392)) (node (node (lf 95117487743115) (lf 98966985769012) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068316684945203691532) (lf 954849989938020382) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724033677) (lf 127552879132686) (lf 114912724033677) (lf 114912724033677)) (lf 2023543)) (node (node (lf 936845489248256136) (lf 83572547584016) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 99517816152213) (lf 116559910174766) (lf 99517816152213) (lf 99517816152213)) (node (lf 990909030104334484) (lf 12348751928) (lf 990909030104334484) (lf 990909030104334484)) (lf 3375389)) (node (node (lf 7895918115861830975622) (lf 810731500105793560) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466523) (lf 7516979264) (lf 1466523) (lf 1466523)) (node (lf 12986944728738600517712) (lf 936856480538820676) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 89620667564060) (lf 13355786375) (lf 13355786375)) (node (lf 56628540203047) (lf 10469769244) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 129751499767816) (lf 57729259986953) (lf 57729259986953)) (lf 59930564993069)) (node (node (lf 7526974222789667537028) (lf 112161125400640) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 7896017206044386557996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040681671) (lf 936845489449074708) (lf 16040681671) (lf 16040681671)) (lf 16577650871)) (node (node (lf 46732801187861) (lf 7379472327789397770256) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 7822320306140008218676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 135253218738246) (lf 135804116164759) (lf 135804116164759)) (lf 3326245)) (node (node (lf 10330573011789929414664) (lf 109961363914776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228309039) (lf 117661435084876) (lf 4228309039) (lf 4228309039)) (lf 1925315) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3309943) (lf 1138823) (lf 1138823)) (node (lf 10478020865789331144716) (lf 711654510547943452) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630403) (lf 11007123492) (lf 1630403) (lf 1630403)) (lf 16443547845)) (node (node (lf 84122371432581) (lf 13087522846) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637733513) (lf 7379508364282998194206) (lf 15637733513) (lf 15637733513)) (node (lf 1044945627757707400) (lf 1044909887320686600) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040911023)) (node (node (lf 96217938911371) (lf 13690830915) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 954857685445673004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226405969936) (lf 91270471270436) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3260675)) (node (node (lf 7822230220957885309074) (lf 109960827043856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639157) (lf 109963377180726) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 1107982276497424422) (lf 1007709) (lf 1007709)) (lf 3359035))) (node (node (node (lf 4630618117) (lf 13087408144) (lf 4630618117) (lf 4630618117)) (node (lf 87421510402190) (lf 6715425576528734748700) (lf 87421510402190) (lf 87421510402190)) (node (lf 125908377182341) (lf 16510050422) (lf 125908377182341) (lf 125908377182341)) (lf 15638257831)) (node (node (lf 1155085) (lf 819750800632234030) (lf 1155085) (lf 1155085)) (node (lf 3154485291) (lf 963857187447767070) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 135249326424076) (lf 59928820162573) (lf 59928820162573)) (lf 2007157)) (node (node (lf 79724190736521) (lf 1597536) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 954858784151830574) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 135251071254566) (lf 48933972369429) (lf 48933972369429)) (lf 3211535)) (node (node (lf 118208171548823) (lf 7379409281792660979736) (lf 118208171548823) (lf 118208171548823)) (node (lf 516123) (lf 954875276826345536) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 1098992670099800144) (lf 6510321741) (lf 6510321741)) (lf 3211591))) (node (node (node (lf 1543577607) (lf 10939990040) (lf 1543577607) (lf 1543577607)) (node (lf 12148121765) (lf 7527172387765978988572) (lf 12148121765) (lf 12148121765)) (node (lf 14430036103) (lf 82472499068936) (lf 14430036103) (lf 14430036103)) (lf 15638241481)) (node (node (lf 112711552835723) (lf 963869282075574307) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068532865973856010252) (lf 117658348077086) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121509793800333) (lf 82473304375316) (lf 121509793800333) (lf 121509793800333)) (lf 1684411689229533238)) (node (node (lf 14161191059) (lf 6641530507245635469328) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 11677728814) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653250196) (lf 134152767569976) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3490077)) (node (node (lf 7896026205551422750854) (lf 98966247473176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 7896125307828606435400) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401323098192) (lf 1107993268392230980) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 774708756708950046) (lf 11208417415) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 6715389548831227346974) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745221) (lf 882802293115224072) (lf 57730333745221) (lf 57730333745221)) (lf 59930162339885)) (node (node (lf 1171471) (lf 524323) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 7896026213243641315372) (lf 34637770711055) (lf 34637770711055)) (node (lf 130855844004038) (lf 114359276273686) (lf 130855844004038) (lf 130855844004038)) (lf 2023609)) (node (node (lf 117108257235091) (lf 94567664025616) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 7896125296833490157620) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254360342678) (lf 130855843250256) (lf 135254360342678) (lf 135254360342678)) (lf 3309863)) (node (node (lf 84122774184073) (lf 954846691403137048) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 14227865684) (lf 12819292319) (lf 12819292319)) (lf 1876069) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 103914386137229) (lf 7379472334386467536924) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 12348489755) (lf 46734412161093) (lf 46734412161093)) (lf 1892455)) (node (node (lf 10268844169) (lf 819749701120606252) (lf 10268844169) (lf 10268844169)) (node (lf 15637717129) (lf 810734800788160542) (lf 15637717129) (lf 15637717129)) (node (lf 7181279307) (lf 82472767504396) (lf 7181279307) (lf 7181279307)) (lf 62129856913489)) (node (node (lf 10671480967) (lf 14228414548) (lf 10671480967) (lf 10671480967)) (node (lf 11879686289) (lf 117659287601196) (lf 11879686289) (lf 11879686289)) (node (lf 114912724066449) (lf 114360215797796) (lf 114912724066449) (lf 114912724066449)) (lf 3449251)) (node (node (lf 1237015) (lf 954842293356625936) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 954863184077553718) (lf 1515703) (lf 1515703)) (node (lf 778267) (lf 101166881636408) (lf 778267) (lf 778267)) (lf 3522875))) (node (node (node (lf 9463472261) (lf 878300893584719896) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 810733701276532764) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 101166881923128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927)) (node (node (lf 42333143965709) (lf 900815593925050414) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772000427) (lf 7822320294045380313118) (lf 15772000427) (lf 15772000427)) (node (lf 100344827885064449117683724) (lf 90169483231246) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 13724904574675183108148)) (node (node (lf 114910844559503) (lf 5756068777307456864272) (lf 114910844559503) (lf 114910844559503)) (node (lf 33538930286629) (lf 7822320302841473335342) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762089264516544363790356) (lf 13960085584) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3457297)) (node (node (lf 100615985488019) (lf 86871619387416) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 13690830912) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1062977067220303976) (lf 14832804045) (lf 14832804045)) (lf 3391821))) (node (node (node (lf 2617368583) (lf 878288799225069596) (lf 2617368583) (lf 2617368583)) (node (lf 15369412773) (lf 7822338307344378200092) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964805) (lf 91268592222216) (lf 48933166964805) (lf 48933166964805)) (lf 109412288176133265261412394)) (node (node (lf 95118293082253) (lf 13087703092) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 783720897457799212) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 101165002326036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577880279)) (node (node (lf 1220629) (lf 6641539514444890226704) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 100067638165556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 13154058308) (lf 65426915254295) (lf 65426915254295)) (lf 3440927)) (node (node (lf 31337759301641) (lf 900803493190172696) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 116561655005256) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 1044949469739286608) (lf 1892581) (lf 1892581)) (lf 3375457))) (node (node (node (lf 40133315338247) (lf 819744752982736926) (lf 40133315338247) (lf 40133315338247)) (node (lf 15503646887) (lf 7822194193255813709854) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852041) (lf 1062946278210371592) (lf 48933703852041) (lf 48933703852041)) (lf 130307833233580)) (node (node (lf 25840603750407) (lf 918844280247222307) (lf 25840603750407) (lf 25840603750407)) (node (lf 11142328842320922066958) (lf 918828887084367916) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130855441318030) (lf 135249997512726) (lf 130855441318030) (lf 130855441318030)) (lf 135256306679992)) (node (node (lf 86321931657349) (lf 95667175669776) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 954862083492184116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603545) (lf 15838576728) (lf 48934106603545) (lf 48934106603545)) (lf 3457325)) (node (node (lf 84122707067016) (lf 83570400690200) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564831) (lf 917600) (lf 1564831) (lf 1564831)) (lf 7047258149) (lf 3285391))))) (node (node (node (node (node (lf 548871) (lf 3195253) (lf 548871) (lf 548871)) (node (lf 237595) (lf 6641539521041959993372) (lf 237595) (lf 237595)) (node (lf 175926223028280) (lf 936833944040112140) (lf 175926223028280) (lf 175926223028280)) (lf 15906709733)) (node (node (lf 9740205143286557491204) (lf 963859941058854942) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 7527055295275178770462) (lf 12416508069) (lf 12416508069)) (node (lf 110514274869385) (lf 8560172030501967134728) (lf 110514274869385) (lf 110514274869385)) (lf 1957999)) (node (node (lf 9731956875) (lf 13423370312) (lf 9731956875) (lf 9731956875)) (node (lf 131403519221927) (lf 7896107278036934131756) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192781) (lf 891809493309505558) (lf 62128917192781) (lf 62128917192781)) (lf 1958079)) (node (node (lf 117110136316053) (lf 100065222246416) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 12080382004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 135255500439656) (lf 53332287332377) (lf 53332287332377)) (lf 3457327))) (node (node (node (lf 7158066364012550996100) (lf 954870333050617872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 94568469331996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112713432342661) (lf 13959651408) (lf 112713432342661) (lf 112713432342661)) (lf 7449927719)) (node (node (lf 1006739467) (lf 94565516541987) (lf 1006739467) (lf 1006739467)) (node (lf 828759099600830600) (lf 7822239229252087496734) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1925323) (lf 107761535320076) (lf 1925323) (lf 1925323)) (lf 1657386792527921232)) (node (node (lf 9346855575561) (lf 117660831318102) (lf 9346855575561) (lf 9346855575561)) (node (lf 7717953587) (lf 98967723868206) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 11812519974) (lf 14430150867) (lf 14430150867)) (lf 3211529)) (node (node (lf 47832447049751) (lf 5829873772398985314328) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515673) (lf 12214599734) (lf 1515673) (lf 1515673)) (node (lf 1810587) (lf 1062957276011003972) (lf 1810587) (lf 1810587)) (lf 3473729))) (node (node (node (lf 11074117765) (lf 900827138058944536) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 100066027552796) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 1107993268728021060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1621357445551800420)) (node (node (lf 80999653353768227677749252) (lf 11678277678) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 918821192918990878) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 108861181181966) (lf 112713566560397) (lf 112713566560397)) (lf 16443416757)) (node (node (lf 792713258540826760) (lf 7526956208386795044880) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93089501971846011145191444) (lf 7896161322331974303790) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 16510222454) (lf 121510330671253) (lf 121510330671253)) (lf 3326231)) (node (node (lf 118209782210711) (lf 7822203197156533583896) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 117654187327552) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 891820484265033796) (lf 6510338079) (lf 6510338079)) (lf 3391829))) (node (node (node (lf 9597689991) (lf 918823944650850332) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 116558702215196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 114358336749576) (lf 44535120453641) (lf 44535120453641)) (lf 1071986469458493610)) (node (node (lf 112711552835717) (lf 12215148598) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 7379508371979579588652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730823) (lf 130851816718356) (lf 16040730823) (lf 16040730823)) (lf 16577781975)) (node (node (lf 46732801155093) (lf 6641602564839673528336) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 98963563216948) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 13288276038) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227941)) (node (node (lf 48932092846101) (lf 10201071640) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592311) (lf 954875278705459276) (lf 4362592311) (lf 4362592311)) (lf 1990887) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3228023) (lf 1204357) (lf 1204357)) (node (lf 1269907) (lf 7526983236581629083676) (lf 1269907) (lf 1269907)) (node (lf 614467) (lf 96766956363796) (lf 614467) (lf 614467)) (lf 16443613413)) (node (node (lf 9731907719) (lf 10603487262) (lf 9731907719) (lf 9731907719)) (node (lf 11879637129) (lf 783713204097630238) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035209) (lf 936823495189987336) (lf 128107132035209) (lf 128107132035209)) (lf 16040943791)) (node (node (lf 96217938927759) (lf 112157702848547) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 7896125292435443646508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750363153) (lf 8707800033984021921814) (lf 53331750363153) (lf 53331750363153)) (lf 3195139)) (node (node (lf 117110136283269) (lf 9664200720) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558553) (lf 12214337590) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691792317210438467608) (lf 135256305746036) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 107212048302096) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 783712103512260636) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377247941) (lf 15838961772) (lf 125908377247941) (lf 125908377247941)) (lf 16040927463)) (node (node (lf 11476787339) (lf 13087637548) (lf 11476787339) (lf 11476787339)) (node (lf 1044936280432230536) (lf 900806791725056030) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 59928551710733) (lf 127552744914956) (lf 59928551710733) (lf 59928551710733)) (lf 16577880275)) (node (node (lf 1225023080250851340) (lf 786467) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12282388627) (lf 819750797209681966) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 11140792358) (lf 14430134419) (lf 14430134419)) (lf 3195149)) (node (node (lf 118207768879251) (lf 85772107743256) (lf 118207768879251) (lf 118207768879251)) (node (lf 1007677) (lf 109957605818432) (lf 1007677) (lf 1007677)) (node (lf 120960373571738) (lf 1107994371796418630) (lf 120960373571738) (lf 120960373571738)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 963877532842246168) (lf 13221798021) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 85768349941788) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512007) (lf 76974940848136) (lf 13490512007) (lf 13490512007)) (lf 1621357445551784008)) (node (node (lf 112709673787531) (lf 107214463828020) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068532865973856059428) (lf 116558836432926) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 121510062301325) (lf 129751902421006) (lf 121510062301325) (lf 121510062301325)) (lf 65428660084791)) (node (node (lf 936845489248239752) (lf 5829873768000938803216) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973625493) (lf 963865985285799982) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364884) (lf 127555697705016) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3391773)) (node (node (lf 7896026205551489900690) (lf 7379508360984463310872) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 855787295240175770) (lf 786496) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1585320401457348696) (lf 8560226106682844512324) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3539287))) (node (node (node (lf 10134610055) (lf 10940022812) (lf 10134610055) (lf 10134610055)) (node (lf 10846928735012479320070) (lf 10469900316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 134149546344456) (lf 48933703852101) (lf 48933703852101)) (lf 62129722662989)) (node (node (lf 7527046280383705464964) (lf 117653516083264) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 810742498443296812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13624729743) (lf 101165136543766) (lf 13624729743) (lf 13624729743)) (lf 2023669)) (node (node (lf 83418980840614172431630340) (lf 7527046280379342618640) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 900818889037381684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 13959364688) (lf 135804116066455) (lf 135804116066455)) (lf 3162407)) (node (node (lf 10330573028832560988180) (lf 7896125281440327368728) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228309023) (lf 13690994764) (lf 4228309023) (lf 4228309023)) (lf 1925283) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3342711) (lf 1204359) (lf 1204359)) (node (lf 10478164980977407000588) (lf 86871887822876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 1441819) (lf 1663171) (lf 1663171)) (lf 16443547813)) (node (node (lf 9731907717) (lf 783720904101576748) (lf 9731907717) (lf 9731907717)) (node (lf 12416589989) (lf 7527082316872943042590) (lf 12416589989) (lf 12416589989)) (node (lf 1044949476249747592) (lf 1062924286098604040) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1958063)) (node (node (lf 10671480971) (lf 13691805772) (lf 10671480971) (lf 10671480971)) (node (lf 11879702701) (lf 954857686519414828) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 11812503588) (lf 14027432137) (lf 14027432137)) (lf 3285391)) (node (node (lf 7822230218758660702340) (lf 7822338300747308433424) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107974297) (lf 7822338321638029361206) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 882806693846089784) (lf 761883) (lf 761883)) (lf 3391803))) (node (node (node (lf 2483200005) (lf 734173610880778264) (lf 2483200005) (lf 2483200005)) (node (lf 104464276209814) (lf 7379508363183486566428) (lf 104464276209814) (lf 104464276209814)) (node (lf 8412670172896167502018) (lf 16509788278) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911047)) (node (node (lf 24740957888523) (lf 878301994572759086) (lf 24740957888523) (lf 24740957888523)) (node (lf 7181033515) (lf 86868935311390) (lf 7181033515) (lf 7181033515)) (node (lf 59928551661581) (lf 8707691942095406694412) (lf 59928551661581) (lf 59928551661581)) (lf 64329148440629)) (node (node (lf 97316511015053) (lf 1335408) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339638579237) (lf 95663954591790) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 12349472824) (lf 64327403610181) (lf 64327403610181)) (lf 3244303)) (node (node (lf 100615582834823) (lf 7822131139562495524888) (lf 100615582834823) (lf 100615582834823)) (node (lf 1007679) (lf 963882476215304256) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 1107999869354557520) (lf 6510321693) (lf 6510321693)) (lf 3260743))) (node (node (node (lf 2617319431) (lf 10201096216) (lf 2617319431) (lf 2617319431)) (node (lf 11611185285) (lf 7822320292945868685340) (lf 11611185285) (lf 11611185285)) (node (lf 8486466154191170060422) (lf 6789077433839769534472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1908965)) (node (node (lf 86321394720901) (lf 98966986031156) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292645) (lf 86868935573534) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 90169885884436) (lf 130305886822541) (lf 130305886822541)) (lf 13798700558169410289718)) (node (node (lf 14161207443) (lf 702640711002193936) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 11677859886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 135252279214136) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 1253401) (lf 819738699360550936) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 918844282663174216) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 936857580050448454) (lf 843877) (lf 843877)) (lf 3440987))) (node (node (node (lf 13355901063) (lf 783715955963707422) (lf 13355901063) (lf 13355901063)) (node (lf 12282355879) (lf 774706001621647390) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 891809492369981448) (lf 48933166948361) (lf 48933166948361)) (lf 130307900154029)) (node (node (lf 25839664226311) (lf 1335360) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026049777679) (lf 819749697698054188) (lf 61026049777679) (lf 61026049777679)) (node (lf 114362766901390) (lf 10067050518) (lf 114362766901390) (lf 114362766901390)) (lf 2007273)) (node (node (lf 99516339626131) (lf 6715398548333900709904) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 918833286473154612) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254360244374) (lf 134154378182736) (lf 135254360244374) (lf 135254360244374)) (lf 3326247)) (node (node (lf 101715094462613) (lf 116558433779736) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564855) (lf 14227996756) (lf 1564855) (lf 1564855)) (lf 7315726437) (lf 3342697)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 846763051944411276) (lf 7527046286976412385308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681079912863791333380) (lf 12349038648) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449944167)) (node (node (lf 110511187435657) (lf 94568939257900) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416589961) (lf 810734801861902366) (lf 12416589961) (lf 12416589961)) (node (lf 5167996939) (lf 90169349013516) (lf 5167996939) (lf 5167996939)) (lf 62129722695761)) (node (node (lf 11745222791) (lf 14227767363) (lf 11745222791) (lf 11745222791)) (node (lf 97318457409680) (lf 94565516967980) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912656949392) (lf 11006574628) (lf 114912656949392) (lf 114912656949392)) (lf 3482023)) (node (node (lf 30238650343447) (lf 116557896908816) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 116560447045686) (lf 12416639129) (lf 12416639129)) (node (lf 680011) (lf 1107986675215024184) (lf 680011) (lf 680011)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 819744752580083736) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 810733702350274588) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 129754184245356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959)) (node (node (lf 42334217707533) (lf 918829992434565166) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452171) (lf 900806794409476126) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 91268994875406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662549)) (node (node (lf 97316510998665) (lf 5829855753602429288464) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638464533) (lf 109962840309806) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 1441880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3522833)) (node (node (lf 118208171532435) (lf 6641602569237720039448) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 963886874261880896) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 882806687940509752) (lf 14832803997) (lf 14832803997)) (lf 3457357))) (node (node (node (lf 4764852231) (lf 774708756574732316) (lf 4764852231) (lf 4764852231)) (node (lf 15369281669) (lf 7896125283639350624284) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 11812274184) (lf 57729259987013) (lf 57729259987013)) (lf 16040960235)) (node (node (lf 112710479126669) (lf 100066497396790) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 7822203208151649861676) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 108861583835156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577880247)) (node (node (lf 29139004465171) (lf 711647910256951312) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 900818886352961588) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 127556503011396) (lf 65426780905495) (lf 65426780905495)) (lf 3473695)) (node (node (lf 48929945346057) (lf 954846689523925016) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 117661166649416) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1062963868517204048) (lf 1925349) (lf 1925349)) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 878301993499017246) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617059360903) (lf 774706004842872862) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 8707691939896383438856) (lf 57729796874249) (lf 57729796874249)) (lf 1067481769849749676)) (node (node (lf 9961376916589078724614) (lf 954873085252239432) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11142328850567594852366) (lf 954857684640202796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1712209) (lf 8707601875600417259542) (lf 1712209) (lf 1712209)) (lf 1007731)) (node (node (lf 99516339658901) (lf 6715425569931664982032) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 116560312827956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 15972810840) (lf 53332287348809) (lf 53332287348809)) (lf 3506477)) (node (node (lf 101165338640532) (lf 10201333784) (lf 101165338640532) (lf 101165338640532)) (node (lf 1441187619047702584) (lf 1062924287105400840) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693605) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p27983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ca405c79f102d19fe40d880a811718ac74540898cbe19fa000c0890002022a72fc1f71cbd1ebe3a7875a8db30b041e746d59cfe1eba2ecc6d90bb21b5276dc23d0c5a09d276cc72d0f3e1eec4044ed7881a18a42ac84469dab0ff411b42df8fea192a16cc2df05b20f3a3dace310f693b4e3ed87749da30b8c26b80ee9d9f17dc3254ecd8c963b2e73687ee9d93196424b4e75882a121c73a4ec78a4e15d2762c5390841380e2098e029d873aac02c87f51d83021c395c7db0e550e1631d806d08ad0e0e1c183c507093afe01e81351d25381611d8e048ee71dcc39bc8110e6d3af6007800b03953aee11e82731d06021a3a2c7fd0e890d7637186e5039d0d661ae83bf06b13ae622585709d6f06d42ba4eb5830216fc2a74eb396d233761e983d515e1074e0e98cdd03ca35320e9c1e303d2338a0e7c1d3002e073a637cc5318de0d1462d4eb187d6171c6624eaf894213da756cead19c635340ec8cf69d5b3ab466e81e119a93ab60f381db19dd1a160a981908d0300740698e0a8bbf1a142ef86808efb200c3be40b189f613d405881228f031eb43c04eab8c46192a754c2b505fd3a9e30c82669d4b150c2d74ea3822e009a750c3f306f93a7e0a981cc9d3b184426b86849bc337846ee86991bbd1fde3cf87f69d3718447154e998c961c3638687ee84a308ec01982cb04a13a5e0c683569d2b02a40914e93815203ba70fc20d1c3e16ba3cec3bb0f5a1e7240cc52f0ae11e3e40c878e84730fe411c422584160892748c0a901d93a3e29486b2900f20744034e8d848e0aec0134e7b80b239ea745c36304e93a26392870d8e1a1ecc22248098c5a111620684448ed3103403284468d7b1af43b487fd10113a1e19483ce9d0b091431c85f29d0738043924e81810a1d963b28e7f903a1c9a73ece010fdd39ee2068445010a39e63d9881b0e491f2640c87c89cef1a5c09184f69ceb010c21e4e7387d21002738c3d70805107e205841e9cdf188420684429cdb206c3d94e6b8b4e16b426d4e698476094272ec06901491d9e20585fb08e2107a398c7310ecd38de25084da8d5b1ab42d74e05867e17f401b825299a317ec23a864a8f230e4c3b7881b0f21333615c80af024503ce0a9819281e303c400680f2998f0fd47024cc58b26173a65dc5bd0846136a3a4c20907de067c11747118ba2164e20284c18fca1f9c3d44237841a08da25ec4bd0b261302387c5b30b0a172a30ec56503371c743ae4195832a003c0cd437b809a10e2182c0090e221c3a141c8190e9101f61fd8708800f182c21b400580aa015c02c8053024a01f40038cc719e634ec69583050506187400243038bfa0942002c2911ad200140008285198a346a141c051052235a4122800500020a0c142837b1a3635b42fe86210605001e096805500a6001c67a84e91975001e096805900a6001c6668cc91c7235d2666c00700a613a42738cd0800f04b403e812500ae014c0028001000e34f46648d2d060a0a446b882850c3e3474662c5fd0607192c3f887110eca0944162831e800f015c0298e37000e397414884e91999001e02b8053000e397434380511c660dec1bc8708800f38dc03e805700a6397418283030c7e1a1c20a8051000e115c2b78708800f120c6628007050a32f22a2c3810aea0ca429381988a8315042a285ae9ccf0cc41e74e658b7a137a731c6c70df93986194837e8fa301340cb47939c9e1e4a38bc81b0fdd163638b87d10b19397e0a981d09cbb13a465f4e37825a01640298e369cb7149c2d74e598c22134c21f4e578b7a16ba72ace530c951396272856b0b5d394e72787f09ca31864027843a9c9f20743b24e4d8a7227a23b6c04b06a2065a003c61f0bf6001400080070c9602fc3fb82510e371c6c3b640b3842202ca722c7fd0fa11c8e3b085d10e461fa23acce450eb118f614186390c7a1c22725c245050539260a981ca9c8f0ae418b83109c8b20843ee4e43831605e40134e4182ea06140134e3f85720c42111c5bf044538f62de854c9c7705f40134e3989d613cc6b24e379a7a33042748d3a9c6b145c69e4239841a048411c4e33848a18fc141473190221cc2003c61f000d1d0e3fe87429c6320743d747cb90421f2a3e6c74f0fbd1dee40f877a8e3b1c743e64e2f8cb212626f7c5c11bdd001e00380010bf6107c3258e2d8f5e20743f84e2b8cbe19f2400c18f0862155238fc71f100138a607282249c4f091c12483ce9c130f9c7044e258e3e1cf40974e238f461d3e40f874e9c4309541ef82e49c3f055c11b4e1d8f461e2640f87889c37105c20c85ae9c33148c2b24e178652384a70ac3d714b5384e15c83df079d38460ae81ee9c1f0f840bf84089c1b0f7c12a82ec9c17089411083e1032d3826191836e9c0f061c1024e05841a06cc11b4e038c2a10f2700c81b0edd1eae39187aa8fd71c343f585da8f0f200c3c3478390421e0a6ffc153004d37f610682389bf7149c2a74df984120fac20282311bef1e846fac8210eb137ce1ef82e69be3176c3f7881b0fd537be10580e907c608923aac3e90e430f5c103840501761ea410d87210ea937b610380bb04361cee097874f103e1cea111c20b0302088a204c20b0445101e20483a9080d37ae10385b707ae08622eac2090b8e0fac11745d3814608122c8c5d50b22174a6f4c38f07ce101a6f3c4a709e9) (ReplayFast.packedGroup 6 0xfe47c14f8f82c608627c6c3cb05cd3e2e293854a9f13166425f4f87831a10227c2c2c70e293e067c084ba9f07043c6fe4f818f7e1d4a7bfc0dd04493df61728f7b857a19ea7bcc27706153dde39e875e9eeb015c235862d010e39e42234ec389123b0a7b9cf4f06820e4a6ffc06f1bfd3dc631682728f2f17f401687270e4a393c700830304a6382c1ec82b50f2d3be6043800500011e5e31280571c163bfc19183ed05fe1e1c3cb4ec580563be436a8ec49edf049473d4f6d8e561fd47b5c6250c9533463128cd09ed300ac23b8f409ecf0cfc1274f598c323d623b2c76504a53c4e3028f129ecb01142098549004e10fc06981989ec7012421c4f618c32013c21f4f5f8cca0b0a7aec02f010d3d6e0aa85309dfb00a40298efc869f054c1a781969eb3013c21e472d8052187c096869d0e5a021216fc72b05bd3d5e305848b0fc9380e0268e028fcb01243f24f558c163d227a9c4ef0b5d3d3e1a08f4e9ea3181420f4f4f8c06094a259c60509653d3625186668f270ca41c043938f260e4a7a5c62704e53a0e313805702560bdc0428e8304e53d26242843a9e8f00e419f82529e8b01841b08efe8f931f243e94f439e761fc23d8c1af02b51c6e01d86051e820cfc3d8871b04a53d0629c84209e7f0f1c175458d80c6156c2c687b69e7b189472ace050bfa395279dce4f04a53ce60bf8f3787c23c962e084089e3318947924f138076108412985331e251e3638a878d06dd138e02b8ef889bb13742d284e29deb054c78c8e9e80c7018c77a4f358b9e1e643ef4f3386623a3a160c2c10be516b62d684f69e63152421f4e2d8bca19ea055c66501560b0a322ce2d0c893cbe363854a8ecf12c43b34f2d87ee0f3a2c7ced70ab2163a795c74f1bd53b960308ee49e530b8c2ef4f279cda2022792c5fb0c953c8e2fd82749e4305ec0ad48218bf2192a01ac03510411c4e38981009c8b010c305843a8b1f1edc722858e9e3b0fd41194f018b820882389c7370e25193e1cf83828c9b193c2eb864c9da718447884e038a92380a761c06d10053aee25280b2896712cc20f4e099c1217ec01c87f11c621082714cdf5045d382e31282729c1317ec3244ded8c6e115a410c4b30ecd1eee3dd88089027054c409481f8b5213da40ec0cb004d1dce080877304e51eee3dd877704e5206e1fe8dfc902707340e8880587ea37f231fc63f08ad200e31984569003386c78047fd80ae3aea3fcc46d1d851fde1058e0a8fdb0f746f6408b8c4a022a3f3c0651da518f6122863c8fcb104c78e47db88d21fda36bc3630dad0c0e11d83028fb316f44004219840e0862115c209045508c610482308faf1704714424f8476093a129c23b04a5086e103821a842b081c10a4217840e085a3d6c38b1c1108be104822e845b0824116426f847a09ba223c40d088d09ce11e827284e308f41384449881a11223b0c7ad0ec11d5e3d687568e7f1eb439f47c18fce1f923cfc7e70f811d2e3f3874a8e331e7c38c47b98fb61ee23dfc8030f7d1cf6401873c8f33207c3cc4715903e1c523dec81f0f791976410865c8f3720843cd478b90421e2a3eac7fd10251cbe40e872e8e17206c38546ab900a1aaa32ec7f90cb9176e3f685da8b431f642d047d38fae16823cdc7d30b411e663ea85a087771e641dd47978f360eea38ac7970775002638a80088e271c4c004470b8e16002238cc71900113c7e2f5867c9dcf082c7734edb80ca3b6a1c2c41507093a9e1218ea684a317fc128480980ca20221bdc41306f539662098e58800f104c003415b841e056a161c2470585087e105821e8443082c11042278416089a133c24304cd10e62098438887f104c21f4457882a115a199c249066514c620c8530846b083411a4233841a08ca21dc413087510de20984369ddb18ec7764e3380f238ca728c4131ca13c76266843a9d9b0f2c1e3837e8887188c2068ecd08853c6e0d580269e33040c0134f0d88ea3c32177c5bf032d09d6312823d1e1609d2174c2e907820bba78bc5a509f13c560ae81fe9d8b11d4762476f8b4a13da38bc6230ede1c5c75544d58c22135270bc3f31c2d3c4e19a81968f671f7c2e647778f3e1dda3b7c23d081a1dbc3d98275088e0d7c2ab81d09e23128426f4f0f9cfa1922386c6230e193c3601c8cd11c5a3b12045c08b1e1739f43254e998bf6188c74c46818b821a02784c7df0f8f207c3e34ec5881617ec7624f07848a0ab2779c0570c963bcc77c4f059c460ffa77ac40d1de93c0e253867a9e031ab42d781570a613a962a38ea48843102c2104eff847a09d2772c23d0c4a3b92744c6231d113bf609380849df7188c2224ef9805607940434ef78232009a77ac55b088d02b605685ae8fef17e4755472d8e5a1fdc3244ef38fee1cb2778c69700f93bbe0a881db03513bb620a80770ade115a775c5bd0a9d1b5e02b86d6902312842d7473390361cca3fdc8110ff51e56410879507753b4e2ad8ed28e8f1e7c3a34ee98c0e0222769c40d0c5a3b4c1b08eda9017196405246d78c56022c35486d710161dda2aac6eb070515462a885a30aa910f6209843c9da73b4c2234ee78b7e0882772c36104e93b8e2d4857089ab104c02484d49dc3016476cced9010d3b7e25084f8811708f40454edd8a5616ba769ced30f71135626b843a898f135426385ae9d1706ec1014e7f8db6)) (q (ReplayFast.packedGroup 6 0xf041aa50cb822a009a864c2371c3e0742554c9d91742068455448a5865a1aca451c8a3114a17ca3a5c74b0f51431e1fd81211c8d4316371807ca187129c33350c18656009a85fc2f906ce08aa85ec5c1044d42ee05a8226a173061c83e42c38946129416142c19c4e0b041e750b787d60f9c5544b2d87d22cb285ace23080d42ce6518d3d02523302596c3e7165942c60968ca29c7f0fec71f435ba0f60d6a857c3cf1c4e0af42f950ada0621d22855c01d03a142a60338234a14f108c26c50a587fa1c22851c18d044d428603e909f8d2a17ca84ec6c720f941c62df90709e9b0af47a6509b8d6a41f284cc6e51de1425e2e48230a12b145c65d50938a2e3c42848c6f51de1423e07c819f045542363478f4ca1170fd41e75089833a07fa7c3c3e11f0d421e0d390858b9208ba841c3df031a03a41135081830e154283fc18d20f9186e34382fa884b109430d507d88461542140c5f30dd20a041bf507b87960bb2374c6df0dd217ca83cc2550561419622585769ecb18547b24e4d88ee39323b9c05d0ee540ce3129032a02b015c80a501788d6405a809c03320253b1623a8ec49e4711d47914e9988be3a62340c00d0d013f8e3638fe2a09f16fc8324ed389423b4a81bc5c5209d3d2681b8f48a07f17e480e4fd78c0640fa222c05908893f3e1fb8fc29f3714bc7eb4f998a4e3f3a7c7c3e11f353d9e1ed8f8e9df300a477c4f4187be3e62271c48109c53b4601b8f66896700cc259403980723d0237fc0491da11976380865c8d571bfc355507787ba40427a8c03b1ea13dc60328f709eff0f8c7bf4f878b7e3e1a3ebc20b0fad3cc630a8f30a06f105481b463f80f218fa753c04f1d4d41d62da85070ba140462dd9010a0e716ec2018e23202141c620482250152390a837c18b044d3f8e194818d1fc538a60ce8e28a0db09dc750506b87aa0ffa33ac6730ce941a63f8901ca0cf16e47f450458b76411231dc3f9024208ca2b4c63b0ad2115a832c18d0d8e153a769ced309b5418e06e8fbea0c3037c7ea505f833e175282ec3f5065206cc1cb905b8dca0e0282cc5c50b6e173a78ec1c71e39187630e822e9eef08c47bb8130a0af0f8411150558b92068411750538b021642828c1111bf9413e2bd8e189ef30fcc7bc4fa38d8e3e8a826c1b307ea0df27c6c3df1f1a3e62825c50b025d410e82184f8a09301347528fa8a08f17041125045817a086a821ce9500e613d273fc6c10be51b863708e7e89a7131426985ae86e7183c742437186e60ec41b847f9805a17f43fc4e0b80ae382a789ce311c9e3c4a798c04d1e61391676184890c1639d48208e44884300ec30284209e93182c2428f4900f210f440190418b7a128472d503f868a094a81ec42309313c3e78782729e8f145c7574ec186c209d23ddc0650f75255601d86051cd11dae4aa81e31d821daa3ddc62d0f7539360f28e4c92ab18147a3493d927a25040b28954927b05b40b3893c883f17ec20f503b8906132c72847fb889e124a345c7fb0d150e1e3768386a07306ec0ff45ed841e08442f685ef004d408e2a49022888b11842225037841e08441228079004d3a067408e68a06b0774000502b80da010c81584870bc610ea3b9c2f70c4e1dca819c5f70c9140c66fb84028e5b11fc2fe872ca05f1df43d344ad895a1e6a816c6e30ae13dd60ef855b1ee940663088043091a4062815c20f0422104c02180268d0717bc341502987420a9a398c6071c55032639880c89fc70e641ab482b80963f8a223c557088d209e415857b104d409e3938080a04b18448124685809a1a12812c4cb0111111e02c8446a0470d440cc4e858cbe3a12810c243048a0aa280fc72b0fea4076310864aa03709841725019899610ea80bc059202b07a4043469986820d8c46546478d32191a809c2510ed61cac77c4c438b8e3faa603c3eb0805301660384b509623012603cc07096e310a808c0c50435403e0c383a1040140361f3836b2017100c804c78f0f49198e33185aea00f16dc7c75005837e07140134fe386a2099a33ac6750cda3f8a801c3f5038e08da800c5b71fd13ffe1fa81b304653ff60da82349ff706d411b4ff987ea070c1194ff78b6e3fa43e685ce9feb16dc7f487cd0ba13fce2c8812f1fe31cfc3f44fef81ca089a7f6c5a90ae93fae11882d58eb2173a168c2d507560b427f4c3dd0176086a7f3c4a109c13f96086845509f53f8e6f886489fc3148c2be853e9fbf05fc1ac4fdd87aa3eea7edc5191c6d3f66307867d0bd61b2a133c61704cd0c4e22a84fc861f1a5c18983c7061d3f5e0d785749fab06047734fbf87c23efa7e9c6e31de13f4605a81489f871bb47e14fcf830215327e6c2771d9a0c327e5c60d04cd3f2606f82209f8f14bc0ad4fc59dda18fc1bf4fc383760e027e0c4a901653efe0bf821e8d5f1abc29847798f2a1de41674fbd897e16642e54fbb856a0b4a71dc09d074e080c0a3820502a601bc0828e3a9f7302741d082049f5b12a47d64fb784aa0cac1a94fb5833a3c527d7c0d91f5d3ece15c831902261a5c1fd83109f6309541a94faf819a009a7d6c10701653eae18e8255054d3ea6308843c9f4f09ec1be4fa581c2053a7d1c1870a9d3e863c7875c9f3f185421d4f9d8a56056a7cdc17f06ad3e6612a83549f2f149c2b94f9588a617ca7c9c18706ad3e4603b8e489f07) (ReplayFast.packedGroup 6 0x45be2de84d8a2db14440994631871e34da317c62f0c6145ae1d18f408c3b172430e51698c860ab28b1c5b922c53a4674a800b1d21459e0d88234a2cb16e41eb916382ca08628b0c0d10165457e35a8354a2bb14b436e86c11149456e34b8314a2b31bd4852515789e615da854c0692151455620e8dcca2a708dc0378dfca2a30f7c0c480e3043d453e7518232a29b145c781514b894213f28a4c06903953c0e27b8eaf1e0518c63188708a28f112c27a5145807a0292841c5bf2105450e0068122a28314c42d7513f8a2204c289ec26106b144ee0ae8200a24708dc8918dfca2730f7c130818906a544de19491358dca0dfa846d08d226701a40e8513180de3332879c2631f193e9e00781d08027004c5e741eb88b2192a009c3a3126a24c408f89ff0026082c1ef81eb071e2e9c1948f4121fe1b041fb91010be61ba413e837e8c33070c7d341eb84aa24d408f89ff0026082c1ef861906520d4c0c4817703d601ec03f8be10cb20ab413d8e8d1e5907ae12a83df0c320ca41a9815d00263f8c5fa84070f4a0a0c08f89ff03d607cc0ce857d1a6e31845fc828f0aa9186620387a11bea44c45aa83e904aa047c4ff907b0c3201ec03f8be10cb218f41564619880e1e941418255126a24c408f89ff002643cc1ac86ef214a1a4c3468618a1e724d4498815d031205dc87981eaa263047c4ff801304160c5c69b838f1c2e2e9a897c0e305c938662be8e18a25b1bac0e38380a257067c1b750a38b7e428a892c0e92217170478850a1903e15ca847c3e7071e100a4d6d08d03a1004e009909100260fec4d68329220a1b9403e830706fd26b6009811f047242dc4d68b2d8f4237d44ff8ad920aa3f4c5fc40138746004a31ec3fd0c79004e1ef811f165a095484783290dca0fdc87f8f4106a60e041bf86c70d82054c03a819300260dcc384508f951a047c4d687a11bea41ee4ff8b5515b2423c5d34b2d84aa083408f83df07fa08dc713908d165a0ca437283cf21fe3d041a990a506fe0af436386c10c7217cc0098192965b0f7c12a811f07fa08dc8468dfd00de2cb431e89ad03a21b8c83d8d371a4e351c1b18ba6a11b0cac0a98352a0f70ff431e8237033a41ea4d6c407080a0f5c4d6507b823e41ec4ff8a45871e2e9a4d6c9ad071e291283dc7a50506095408f89ff14da41ec03d807f055a19645f0507b83d631840b282a31cc62fd2833c6ed0e113f7e0ce822e9d7f0f1419590fc9cff3afc1024e0d836a07fa58ac6c706b11ce6363818706b1186687d8e7f06b10be61ef907b06a5047e17c909905f218641d2811e8c332e9c1f382f914da0f5c39c86190f46101230ccb21017624d449883a50e9e1dec58a904520ce3fa45f78bf50b621b1c2a8854f06b21864294824b05a20b3433482b3211a1b84850473994da2e9c1f382f905720f5c49a8931074a10143d1874f224a411487d8bef1de21b8433b908c85f30e9439c832916aa0fdc7e786e507d22fe41c0837f036609a456c80f921ca1d7c6fa87870f420be41d584048e73442c5968b550e722c841ea8bfd080a0f840bf8e0d0f461dec7dd8f390ce62fba706c0b5017e089c2e08bee8e732d54498893522562b6407c817f07c242f45f783a521f62e9c5968bfd0a161ce409780b5225a383433d865f1fbe1bbc38483c51f613f7e12a8fdea25b0f2c7d8512b87fa3efc11b8dfd01c6448e0d58ea2a2172cb45368b552246442a894c6c504ba0d62885cb21056a02ec1eb83a5080a1d543d185b90e9e1dec5fa8b15059a1b1c8855123965a29b41eb83a5080a1e843d187a71bea1d3c38f904517de449489180b5043616e45fa86c7224f09541ac512582ba061c10c85b917e9448e5aa83a522462b6407c90890455448e1d290fb17fa24d449891230cd219dc37090a50d0e1a8432186930be61b0437e5123a1f60f7c49a89311c1a0f2c15e83570dc21b0485286930be5424e25084e121263d6239cc7390e7a37d43c187a70456101c202836107560be2333c4a70d1a199a890d02f1fb9447e2258492a23b4364822511b8176328a88cc25b06a52c560ae8187043208542dc80bb1629445e3668ef08e7702f439d511587ae41127c7c06700de07f2186c27706fd047e11c817f07f61a5c7788fd30dde3e3c7ef83cb06564454188830d023e0a240ea8200a22b0a1414c83150402047c0ea5113889613ea888c0990409443e0dc84510aed12f620e84bca21b168c2d484e0a217092c1ac510984924302883c6e5033a0e02863c697218d441660c8e16a20716c47075101857a0f3a87fc3df04c61b141aa50bf841237d43c190bf0f293c6e0d88f1aa1fb3a8c6fe50bd81d242f287dc2630d8a0d6287cc6b51e8143de37290a49c4b38943af50f583563e72879c19d046a3a8e08e8ea2a1e337dc11750ef8a4e3ad2876c3f1046143ae34387089def047c77b4e13841e0cac70950e98caa1b1437e50cb8236432a873c26103060d627f7c1891fdd439607c83f1212d438e7ee90e18efa1d4a86fc06d0401437674a800b1d25436e0bb8189004d43667118404a1af06cc31d50a78b7a429a86acdf708093a5e1f08e96a1a737dc1184a8d87d20fac54650d18cbe0b9a1a6c3df07960d34172463d8c7a01c46fe50cf8b82424a1b9c639048a0dcc2f982bd079e0bb402285ec93f316c470d49b993f2069c4dc50cd8796))) (q (q (ReplayFast.packedGroup 6 0xd541ac8249031e3afa130c3df023a045c12182611d4644248b950a387c2428a790c52b1e41498e03f81f0a4c311e46e6508b841a422a839c3dd20e5497e073835b09b9497686d84089bb30f5c10d4dc79b8e37442308dd885cf091c1734dc788da11e46e3525b82fe08124a4c9950b1616144a452599366162c55752578b0e2f4a92ac0591d311ec629787b0a4a7394421b837b0c2a0d62928c6090c1a0d52927c25507460ac2926c5b31789492e1ea8a80977f37dc31849e193c2277c2c08bbe93c3161c2bd89e0a49349244fb858117e549262c3857b13f5491e2db85b50b6629721adc04f06b5491649f858712c54506195832d2281490e1f0910906ae0d5412190da9e0f090c783522b848648aa920c0bd140508b62e387230459036e06d8026a47f0ca491ec3f706f93c861958f208d07178c34147b186561ec291dc0ed18a148e62db85b514c548de2da899aa46b00340058122a46742941fe8eed046d42be1ef90aea46316dc2d98a66a45f0ef4384522d971e421c5e5522b848a0a9a914c74f20ed375e6eb8ddd08da323a602cc05185d489e68c82cb1aa118463088436a44b0f5c1ea8a269933330c6a58129194931466288c991956049c6334c99825204ac62747598eb208ba628ccc9193204b46284fa799823e9c69e42d58b8e0b541175223817e02ec507522187d6434a796c3291e59487e2e285ce9d830184760521d830605cc751435b87be0124026835aa16334f48588c5ea43716d4564521987aa22aa90bc5b5177948566fa8748a4270f8410590c19c4e43041e75211878a1c22814c2552051411e06f9046a41f171c1f5920d8ba21d64118520b87e2310a904c3e90c622a02903c5b50b662fa27f5c5c707d63faa902c5a909f9480e1ea8974a15700548555201863a02740a384eb029d0bce1f8820905e5468e35f91a2a3ff128407085191cc947f683b8e230c6147ee1fa9050a3f3044440d5011818a19cc80851f787e241528fac19519b50dae720820485e737d43c5879504560bcc1b54aa9836e09fc1c149b993722aa23aec3ef0eb93e662df8f988ed700bc3b551f38b7e08928a1c067228602928f8c39d04ee3b347bc51ed80ea392a833c02d20cd2b468f6917493732b444dc5129874644a2897c257225d47be07191b182fa087a522d1b1148a2d92805c3e7201547b600e80170245096e1d0825b01320a9a7d0c32307de3e828f5c3a70405479e2e0817d23cd46be0d691ae9f271b1c7c950bd87c642f2837c5bf07c6038c8374f7781f23dda8f4ced30cf9479e0728220a3b30cbc8ec51e584722b628f1c2e3063d46d68da8b86a3c31b742968570a3bf16fc72d51679d46459c01345058a0a04ca895c1671fc11d763ae878f2255477615a83d90e2944ae191838d2255476e2ee861322f147661ce906ca3af166c3a451a1a34213e21a5c38d069541ee006801d032d387e5f78b210ce62ff23ebc20b1c4e17043eb84a11c3e41ea804c391216a3d9a1b6c32307ce4664804836ca3ab37dc8cc51d389d63c428e8c39d06fd402e1c5900aa39f306c3ca51cd81aa0bb28e5c01f0032048a8e4c3f723821a3438451c78dc63b1a8e2c7450351470e3728708877308d41dc838286df0e341b751c18be61ba4349870885fb09a434382fca37f1bb476351bd8d6214bc19951bb86620dfa806c3232019202e40582a6a01b0e2c80651b98a3e13da81ec659207944761eb911c86930c8c1c58348a36b0e2c5d351ad87223c147b343b981ea46d2190c3b9064246b28dbc32f070146d613482fca2d31bb477850e180f6092c8b4506788d618b43fe4041855201041574c0f87ee419a606cc0d181e1c52808cfbb21c2404219cc339059946ce6fb9086a30b19641574751a30a1d428d8c38d07222e328d7c32f20d90c261f3906a815f0c2405740418082099a8d6c37f235709a417d4e8f86620c0635f8e8e85fb0c041d982fca35346442d48cbaa017402c3d651a787b616e40b68218a10f0fbc84351a58e9e08627d0c1a70b920dbc7d0822e86930ffc70e8348a3471b0c2f94fa78256317a167c3d5059d047e08f8fa701dd468627e8b2d8896147a330c66109f9186e1ab804b06a9047e00a800b01dd004e30d82390c3642645e7811f13fe2b641f5801316420f5430d8ba7071e2cb41ff4e5d9d7a39728cfc1cf19dd4676090863b09421a5c778919b89f2452c28b8eeca3330f9c1ff51978c1a18241ac519588964282568c1a3033e2b428c9c5272323108c71e518f8c1e19f28c6c4a71cb5427e19486c50d820a02348c691213d070e0e181bd004d462e2de8dfaa313011402383589ebf16f472d40af815e3d7a30dc3a30c35448689086309fdf17041f08feea23314bc2d750fd87c2062488c507b9c3643f2318c3d50809186e009812516aa0c7c5908bcf056a047c1f483d5080a27fc3d0878320f60ff430d8631174d186e37291370e1209a430d507b80262d545908bcf07aa0fa420287a11bea047c56c907b01f208ac883c32907ee441a8c3c75d230b0a0c0f751838d6a05747f04f9589f213ec2538f94a3030e3c6a6512d87ea44b274bc6c71d2d45ee36385bf22f545fe1a9861706ad45f62ef8d428c330fd430c508b8652422a8bdc18d1bf545e615482b100d6392a8bbd0e105a545d603781caa2e705ec1ab5171856a0b32258c4b11ea1) (ReplayFast.packedGroup 6 0x1f7a42ec3d30722100a42cc1a119ed214e69a8d8d05ee334a427c0dd05c9212e7f885cc908f057410c484587ba458a420c5871fe520f66548d1b059635aa41cd21f200d20d61f586308af30fa42024553a512164220ccf6b1cfa09c220bc3dd2021006e00d8934882b067448d402587d600861eb84048037212c01091f910a60ff4012801b10b2206c11b81d10dca20d449690a50b02104e2758d6e8043212c012801b004215e420981cb083220e420a883d1089105641c85c7082a105c2a9875f1bea1e1c3d087dd11c613dc27a80f502261a1c423884111c24a7c45b4847919e4a7c4594841871a23ec1e991989073223441c887f10f62204444838d07a617148cc87a30f521d3c3e0900720ea217470d8884907b210441e884f104f0e2c1e991d5210d209693b8df7180d104e44a884b10a6104c42c81a11259104e2e390991096009400d8853039a008420a8417117637d43ee893b11d621cc2e8882709fe13dc20988dd108d104e27f84150826124c09a890b104921ce2db8917120e4924961887291d7304c4fc85ce9177171c2ea822f07e222ea2bcc84b11d615e442c48eb804a006c1cc905b10a607322bcc84b004a006c0e584191b92371c67b4419882a106437185788aa71d242a983eb11c1238e27f851b0a32245c2e68d5d11bb160448045538e92415447140218042154c47d402189fe00822a9c895115e154c43948af8b6e0f5c94e45539096225442c83eb041639dc1e983d511ba22bc2a98def1242245c2c3836b05aa0e8c88388ea9cef27e494e4daba51a469a425c84b1b55008620a801b082e008473b84f493332664283928ea59b1efc3f152cb872a3d02964c4c1080548a691487de8aa706342a952c78b6e1fb248bc5b5122d4b162e687cd200d386e10585c11c351d460d187509eef0fc47bb50818d8e4202961c0df12154b0606f90a2a57f14640a74553882610642df8552996f0e3c65b52bd8b82037c11352bb87fa3fea7e4c5c11f91416e19483f720b531ae2308c6aa573027c1024e239c460862893c3a3224d4ade83b921f8f9a16426c0c5130ba123fe6c08d4d0682347a413c93b243e105420985cf0ba213fc249882711fd487e48088ff243d44de1fb9136a56b027c92d52b1833a17526e3c93b120e371c4908587109621626e3c4130d8e15440c388590b02371a6d5c93b120d157e2af8daa9b8f214c4964d5d8afe162c427493b9aba24ec95892b5082a371c23a8d68a56b104c22e84691abd4ac620982a32562117469c52b1882a34ea938c2c50cf9357649d8d5d054634fa6aecd7b082649c422f8d5ca4e310546b3502d9b4a11846d54f81805a3d3a6e4c8eb033e068c4444dc7882a104c6ac4dbb9b8e11ac24084771b91322e22e8469190d24ee209893b191611ac684c45d18c5322e20a8c651276104c20a84771ab124ee20a8413124f35746b3846118d1246e2e383ef24e120d649d851310692466237845d1915244611f82410e29242e20b84130b7a147426d4853882a1064816484d817a3e02425c415082620be32c80a30929209e4178919124e161c2898827109d20be2bd8581123621342898827813e209a412c82f121624442c085131096027c412482f8a0e1424493882f0b02027c429455f9b76157c6844645806a11c43224081824e0202042c053025611fc042405580aa4ac2740c059005a3a02959c5fd0c914ac601681dd010d4abe9578d7b1ade11946b352afa55e35c42348d64a55f11ec2318d68a55b18fc27b4f0f80ae3c3a77dc05f1df516360f0858ca5571fbc73684458c4611120f1c0590056078c04352a980aa07747ae434f80960d3a386c70d0fb54a9e02382db1d2704dc7495023809e408a952c029025a02127aec4791eb9191e2fb86468ee7029c3b952a38dce15c2950c9a50ce6266a787c6251e1d0ffe1f583d306460ffc17987a08ea305943a89162a53f0fa420283ab05fd4a761f585c70e21395e2508e56a5371b8c22b47918f223b6a94cc02d1ee54a5e01680848ed318b43b45295a1b237aa949c57b20b131de63a845d18ed27f62818bee93eb16a42d2854a933327d44c98501133127d6287850917ad27ae4fa89fd0b0a27aa948c5bd0a954a3e286851313214a363e685cc9fc316cc2e28fe125173c242e6436b833e0fbc16a400d801a002c04d836aa5131a8c38f87e2a50f13042c852858d2613d289bc399226d41fe363907ea02f00b480b468184161a0293fc3d724fd46be1cd91aea1eb05d487a4fe387c23f8a7ebc0371fad401e1ed90068e2f019438b4ef580de3bd27e2c0771f8920de4438581106d277e52f857b14b927764ef8bad0b0e27724efc58b0b0a277a93dc3d724f543ce30490f29baf182c242843c992b371c6eb8c85990a11c464a528386aa380c1a9528187ba086a93fc3dd160949f693e8bdf0af62f7293ec57f0b0a2fca47fd27d120215ec47f4739874a1ce293ec57f0b0a246293dcf0504351ec60b987b0a4f3185421f520b81f2482a93bc3eb20a939c61f58e70a4eb03e4876527380ee115a938c7590ba149be5a6857b16a136d65e2857b17950d6e1ad84389b2716a42d2854e8daf366c63c8d931b6e1b5c6da526d878a0ef41aa526b8b2249a626084068aa71b1c2a9526782aa064a173c24305cd49960f48f72a2e716dc4ad42618b6e296a0c7c3df04c2)) (q (ReplayFast.packedGroup 6 0xd0465e42cb84de0e7400281250486091415382ad04920d7c32c831f05e20fcc836837f1dda0b2c481848f08c63174697846b1a55123e6a68d4908d63182231c24308c6319468d8d6703d24a62231c5e304863b6c3b88e4f08c6347c7c08c6888c724d423584630fca319a165c2450486327c6508ca5195a313c65481e920cd09be1ce8125048a090c13783f305960c7c15342cb906e0d7c002839d091e09bc09283bd0bd2178c1228011003217c400f80a505960e0c0ff85550de2380c22b86830f2203ac0bf86ca8f2332846528cad195232746578ca708ea1f9a165c837024a004400c80a503ae0d7c002839d04de0fd41f983bd0bd2092412181f503760d4c22b82cb107a329464d8ca9193e0cfc3c8483d8022007c0758f2501dd0b2e09291cb048a090c6948d15197e0b2c66c4837824a09bc1f9839d0cb20c7c8104775906e222a341c2450022006400f80a5044607d40758c9d194232b465380611e46328c1518cae85970cfc1654393867e38140f3839284df09141ce826e891f351400f8011073a00640928005196603ac7958d55063e090c6918c31048e09241f983cf043a33a419f88d8859721e407c88b0800b4264092848f0452472c00280bb017e0b2c05a801100320e746618c99024e03e463088bf10c21a0c7d080a48d0702fc28b88be891f22441068cc7000a02ec16580b50d06123c437468384861a0c1ce9226891f12842f785e30b823c044338ea50cfa1382138d221080d00161ce82cb024a001444b827107ea21d48e5848981f2330a138c24504df092489a400584860b2c68c82451a5217bc2f1824906be0bc41f9906d06fe00143b88e4f04a219f46a840059db609c41378d490c4a00147768d4f09123182165c8ab07120914124835f125a123c1bf837d1b12090c05a81250022006442480a51dda20f43ba82cb18b6215403f89028eeb09141218d211a6231b476d87750e56405c6be4849848e092412188ed10920f3a476cc15059630ba424c0bb017e02d442490cf10dd234e42a88d9072223da433c011004617043fb484990ce21241f088d3072223b26c4c5ef0bc619f2247c0b5024a0914008801904860fd41f991cb063e0a9c81090b3091e0292496c0bb10de02fc1c480b50bc60914008824904863efc7ea8d89122623642e08fa10682089462d82ad077a19647e1837d120610f47e2892d1a3d3e8612282490b823c0411281f5077a0df26c4c0b51f7e178c2f88fd50d9617bc1218d23059619f46c4436f86460dba6ddc38b1f41325604c8257054d322e13b8e60990301bc03b876e92334a844ba43118622386c18540ed9b76325448c8c8b1901005600a800b01d94a5e2258f46a06340c4117528fa102394439c528d8b8e16dc2c592c4a5130ca41cb8356a4d70fa48fe50d587d6435493a44c18b0e171c20384c11f29497628c8f10a48715fc90ec50f0b21484e2da8509253947560d0858105a947260888234a3830fe408782329fe33fc409851a38b02173a8cdc1030035461e6fe91531c75459e2e28f94a29f14bc0df8574a247007400b8f2aa213160482c5107816a388286dc5c724e93c2622585728a7f15ec29185cd1e1214fa08cc2b901a204647e04e3f8942466a342c6971c7d153e2a786850a951d2e32c8e6283e707cc3a58402a1970674860cdf50ba942d62938eb8a15f4b3425c509f87d6461c1174d95813a0812680c6930d1a17ca1b0c36506c2365204dcd0d06c63402049c09b0126009a838c2e11c4d412640f8eb8a0231bac0dd8576a00b17ec02b8f6d1eb93fce05480450035179e6fe83bd04490a062f283990652179c2ee82809f6342d47f44f3b82c60e4485a82149c1300dc3248e090fe2059c79d4faf8cbe18dc2f9412b9af2334c0958c709f2b16cc2e74dff884e039426d47598b8e1d642e646b7894e1a3427c46018c02102c4aa82530d6e19d200dc01b1bfd003600d800c9e87006c92e4f2b8036490a78dc01b215d3c4e00d9108831f006c0c74f0d80364872785c01b21813bde00d92129deb006c86d4ecb8036468a0e1c01b03853afe00d91669d47006c78d4e9380364702746c01b23913a1600d909e8d23006c3484e7d80363e5273dc01b229d39de00d91229ceb006c75f4e5380363bda721c01b1d45390600d90ca86e7006c1b942c180360b0271dc01b20e11b8600d86e09c37006c742428180360a02374c01b0dd1372600d90049b8f006c7204d5d8036390a684c01b1f5d304e00d8e3a978f006c77a4bc180363a322f9c01b0be5009e00d8026896311cc25842df8c4a015c2fe802d17823bfc16f8087071a3d0c7b542df8bfa0b7a5e0c6250bfa3c2a171c2e31d251e5e02b879711f527e6021806d090e115c73a9041087527860958e7a92770e647304935925a3424632492d88ee11ac6ac492182a607d401f8f128c8f187c7298646922f1eac485c38b2331241e5bd8af10ce62e22480c6070cf91b5630a86fc896712cc36a92a48b1f0164235858e91f7015c94b48eb8c423c32471d1dd0f45238676587da91bb00fc03481f50149233e1f583d70b6e22ee86c821a916f0e44412421782ca085a459c4df209238da44ac5130e2122361e583c106a5036e00d80cf01b5207600d80d7103922264f08bc1178e15f44f148858a361262440c17f1f6121fe289926a90f7144c2c848739e56) (ReplayFast.packedGroup 6 0xb402b82c9010e1c9c7278f4f1b1e1c947368e010c1630d42ab87691ada121470184f309de33ac6c68541067e189c21b82531e8a17fc67e8d8b0ad6134a164c1e91b0504b66a3812d196a02a409b86ff1b161a7c1648c711916019c6a38137009218942fe86490fe21fbc7278e011e4e35b424380a5053e355c7028f4519310b260968cb51a8e04dc05486ff1b161a7c31285fd186630dc02b802d08fe40cc78787f10fde1fd47278e010e560c0c1298eff010e0b24163832307da0eec3c7836f03be360a096c0f5186630dc3f38c7100ae11fc096872d0f2d1f9e31285fd1a8e019c09d8c9d1ada119464f8d8301460a7c6ab87e71caa33f467581530e2d327e0218d47014a0a7c6ab8d830c4a1f9c72a8c98993b010c6a3813b00ce18942fe8487014a0a7c6ab8d8308f639547608c9999d607d467e4c8b88f6360a62ec4d51b15316e23e8d82989f11dc6c14c3189ce3632617c46b1b0524860f28d828e3717ec14f8299051e355c6928d351d821c6c6688cfd19d624843f84c178dbe0cc41c04c138a52395a005c00f00160742606c31d1f4924d680387cd221124b618c82b91ef124a61eb8cc4924f0f5c3d087a31bea1d3c2ea81db04310db61e9836c86930f4c1a448cb8732232a491c5c11bfd22de1e988b6842f16e410b491d837646fa424c6e5109123fe007912291cb0e6482d434f83ee0d3a46fc4651df5235e33b8f4c91a70fb485f43b1a2a64322190c3b10641233618d8c1286db0e2c1b6434987ce0d2208fd0ab023d232e1f98e848c230fa4890435b8c220d6a460c3e11e8522fe1e69140917b0f4c80548b587a64032458c3f71d25227630391da9137181c8794897874a3e4a445c2491ce9221e28c90410b5a0844107845501b6009c2188e6a9107128428c84f890fb060485e4879846e466c40d4867a592173a431c3bd20a121861fd83ce909f17bc2f1867a8e0b0f8c42740c98e0e0914699801900460ff41fb87051b1a239c1b183691aa633ec1d381ca806700cc0648e6890bf0f541eb885e90ab16ec93d412987ae0fac2e388af080a04a48694123824a472c12382490b8e03e486a8c0919820f441e78123063d21461eb816d252920b61eb9294904716a4276857090171d3c3ef9074900f16dc3aa473b87b64112378c44b20910bce285873b222909c61eb8f3a82470fdc383831d05e60fec38288f70032007c0918891048a171c41888c710a603e465f827106c6239a244c3d324250bce47888e5105a004c46b838b05e60c5c416888b0032007c09188c3074e1222375c2f71ae91af686d86bb81f2389234cc3d70b76086220cc57f20b10df643783d7048a24c42db891d11b2469c3a787a30fbe4a4c494837d235a100c42a8389071610644734387a2ae42921bec3eb07ce22441c388e685570e5464540ef8dc642d2075c245002200641248243003e03bc1d386f1204248ac15586f71e5649b41ac81f506fa03ac379809a81d7004400f80eb10c6208c88d889c855703bc1d390210de61bdc07783a70de240849158245055607d41c1809b0d32208a155c243061503be07782aa8617345c6a28d471a7e336c30186a90a760d1435e8fd681df0c2c12283a301de40841de8d370de63984473838f10a90c2e0088019003e0aac1d190210dee3caa155c30b10a214cc42186eb048a004400c82431a8a345c37a86fb0c06351c1558d410d52029435d8459100e41a2185c80b11a622ac42a88d9126234dc1ce88e710c20c8c8cc87a11bea417c448830b118e0ad460b91ce90c30f9c1f4883b061622d2428c93110aa24742c38d3e9093091412483f723a1210e37c86f7204120fe2e387488f2308343c8483d87ae3c148b2438787ea091412481c7070d20ee1f583e710f90c2e122824707f20c2a41bc1671819202e1e983d511350bce46b88e510a242dc44583d310ba0c8c45b819f0f42248c81886e30b360bcc77888c28fcb161c7ca479187fa389a1b0c3e9198909be13788cb11be0e4441f409b8f220d8404d8d0486c30da41b08d908f23367c1b08d0c8eeb22ac49b867312250c2e087830a8ee324d449342e78bde178c6f783e30cf60b9a34cc2450486001469b8d271a2e1bdc3798d450d32351a3a8c3a71b291bc604e922a8dd7091400880190486202c81046cb8afa1d42341c39d0cb21bf2247c4e70aed118e2e481a1213d10660dd855485970f6c8d6426f84de0e341c5884284df20ec1c788cc81df0044011824904860d541a986c7032500160928245002200641248243003e0d7c002839d04de1ad416583f706fa03bc795835901d607d464f8ca1014a180c22c8ca305460c7c65782f10c4a1062077c8d9059609bc35a839d000a049400880230486007c19a84630146123c07580ef0b821a0c36583bd107a065c2118f8a8d97091412486eb06fd1a0e0928243000a0e74137848f0596118c35a8011003e03bc05182450032008c12484a10a2e1a0c11481cd1d420e0c38190428d07004400f80eb0416090c47f8683043a389c1fa87748d07007c00880ef094203ac2e0820b004617c42d7907d0a61123e64f83411949118e0928019073a091412482cb00220294826826f091e06ec231839d049209141f9913488c7090c35a88ff024a472c231868301f2220c443857f11151a0e45e88c10afe230a247c39d048a092491e44639986)))) (q (q (q (ReplayFast.packedGroup 6 0x313c6b14001802e361c000802998e20a8c6a34017805234940008c7100ce12346bc80171ada00ac3f78e6d11be334c0968d35051e351a015c0291a4a17f40338459002e3aac6b6402980ce0004638802b0052363c2a48f3110560d446f780a3032900a60338459002e35b43118d83005233f44708062805300046388029051234d2014c00118e2019c015815303ea00a46c785f900d2116400b87171ad900a62a4876c802f00046388c351c8a121c0338d868003005c69280010c92361a00bc02b0002361c6c1860b009a30d400b80291ada121421e85470a86015467e81df1ea600da02ac633208249ca01bc02b009a00046c380291ada3d246a384851c06363c01680371af2020415083411aad00de015804d0002361c0148d6d1e9234d46a38057090a380c6c7802d1b0611f404387271c9e3d3c1508d56805300a469a80010776361a014c02b0002361c00b860b009a30d40148d790916130c752843c805300b400080291b0d005e016802b0002361c305804d1eaa10ec6b6848b1af2005c69a80298c5a00dc2778cd2802f00ac0008d871b0601347aa8d6d1e62363c00b82931aad005e301802d202e0d043b240018056019c22c80011a6a01546b68623002e3cc46c78d83005234943fc87db03d2077c3f78d5719fa39b403a8375088e397a014c01700ce360c0008d3500aa35b4311845904e60a1c7b080751aae14cc2c68cfc802f000469a80551ada019c22c807b002e35e40148d2504e60a1c03880751aae334c0958cfd11be39e481a4029800234d402a8d6d0c4600b401b8cd300e209ca00bc06708b200ac26684cb1b0632d46c580171a4a404c0eb81df05be33f200bc4c9099a019c21180011a6a01ec015804d04e60a1c00b807504061fdc0c9400180ce11640158625000200a439387251c9e39b416d84230676120c26684cb1b0635b465a8d8b00c6094467e834f1a490cee00083431af20b6c01487251c02382c178872b0fea1c9c727862500ce116403d802d06064acc0968d47058a1a7c6c584d702920c7a16dc0290e561fd4033845900563cc46c785f91ed500a602b806708b201ec01580291a4a00b447d808703ae0b6c2418d831ada077c67e82df1e621c346c742df82a6013421184cd09921fdc07942db9af204b409540298676000603384590056355c16f8d471a4a090c1c98029196a0b6c753882b1b1e17e47608cfd1fe6000426681431ec23e1c078400188b201ec09582c900010e4e312806708b200ac392872b1c021fd4772882119fa363c0a98f31105637bc81140298052116403cd0151b05015603c805484e7351c02a8d6d1b060e4c0f487f9050a349202ac24500ce116401584831b0635e41398d8d0c3e1a746a382851a4a00b495987f50e560214669828d1aae07a402a8ef919fa3fcc65a42739a8e00ac13985491b1e360c1428307051a34947198d57005a0d7c932427388ce09cc6ab446780ce120c6bc8d83048a1164015804d186a07a46a38285060e349471985fd005a0d7c7b98d8f1e62119c6c5869f2026193465a87f10fea393c395825300aa0cd467e81531ec9119e30a8e1b1cb21314356406780ce0e24321802b1c061bf2033cd5700ce0d0e692833b852e351a033cd5700ce34d4139c28d1a8d019e6ab80670056380c6c785f9186630dc3128d47053e31c401680571b063dac13a87f10fde1fd47278e010e560c0c1298273010e0cec1a183ed056a077c3c640679a8e0a7c0338c7080b30a3c69a402b9a8e01646ab85410056361c6a380591aae0b746c1846718e2120467585fd08d23bcc69a44699a8e01641c9c28d1aad0b7631281e3851a34d202cc0591ada00ac6c38d8308ce31c42408d4719d6078c69282df1caa0e4c69a861f06be36341838e3283c700ac6c38d8308ce31c402c8d6d0902351c67582851a6a1894271872b0fea3b3c3268d8b05ba40ec6bc869d1d36363202ccceb1b06119c638802b1b0e120402c84691aae3a240f144698056361c6758d8308ce31c46a384690a830a5c692446983ca1fe2233cd83049e34942338d470056361c675828f053e34d479e8d5688cf351c0158d8719d611a423d8d6d1af240642738d8b1b1a0a7c6ab86471c09093e14c8d4680cf12046c1402b8056351a01bc46713c100ae01582a318e100ae6c1803719a633ac03d805300560794150829b0522355c1028d25067e02046bc812b08fa020c03387271ada393c2428253128a17fc62e8148810334d466980531eae32d404087270e4a393c700824f04a6094416285d71b1609cc812885280cf014c04187251cda20241488d34806f33ac01b806f00ce01cc0388cfd18e235b469a802b0a8100de6c18c35006e349402786271ad9192614d8d46809f013c24288031eaa41047ac4627806e349414e8c71051634d467581e50056015c2358ed8806f33ac01b8d3507770a446a340379a8e0a8c63880371ada121440184e91af20a846ab8c5b077500de6a382a318e200dc4908c2f1dc113be3168d47054631c427784671edd15067ba8d8289df351c0968d87054631c462d812d1b0e351c1518c710542355c164802d00ae021c39387251c9e3d3c6c7854119d6380c24284ee8a8304b46c38d470542355c1518c71005a015c16480870e4e393c19f8ed104a60b142eb87fd05e20c7a277cf271ad90eee6a382a318e2) (ReplayFast.packedGroup 6 0xb6e002887885b300147f94093800a024a164c0051f5d0b1e0028d00850300141404287800a461a139c0051039036e00280da8037001400d400d800a0032137c0051181094e0028f0c84a3001477a424f800a3b2a0e1c005038509260028ebe848f00147514245800a22c2121c0051d19078e00288ca825b0014348412b800a39f2091c0051cf5046e0028e7681db001472940eb800a390a064c0051c8102260028e3a810f00143704085800a1ba2040c0051b9101e60028dc680e300146ae4067800a3422031c005119901660028bc680af00142f94027800a009a02ac21f077a08da008c6e32149001647b8011000a0b9c07540239a2e336c1a28d44802323dc00880050492210c8b580ea8023015400280110046090c0c88843109209bc69b86f50615015647b8005048a090c1d382a9049203ac68b8d370dee35147a0834111b100ee1f0904680671d246fb8de8803303148719076800b001418e88f7000a00cc2f185ef0cfa014c437927f0a32006401d80b523f2212441d84050f461d3c10d85b71261014e28c80df221500ee2f180111e2213742de85c1087a0df432c83a31e0d00ce002831d000a00ec47b8775109e00642f180110066196421d890318da358423b8d7c80670064019800523f2015490c87750022008c7838389074e0e8c37a84010f461e9c38f893700a602d402b8709077a0894177821e80af1dd400285e300221a1c35184ff029213cc24b843b01da240a029c77b11563f744634033800a47e4002831d000a00cc01d80528067001401d89130b6a00cc42f805500ae141c94e887523fa216a02bc86d23fa22a2019c8f30066219201dc113007500ce44f8417117100662f785e3003219ec00c8005027e04ec09285ef0bc6090c2558057182a302460182a3014e30b42fe92710065015e00c8005027e04ec0a285ef0bc63abc02b8e371e2e19f4383907080af17a42f189f88033001409f813b028a17a42f180191e2213742d389f90edd0066002813f02760514123824300320f0c2d6902b05da301460188ed11410066002831d000a04fc3ba8057003232c443788ab018a244a00cc3bd000a04ec0a285e900320f84050805909f64a6c3844059800a027414f824504921c0c1bf826f1aa1015e002813f027604941228e27196203246988773199d01561f483eb10ed014e2f785e90bc617c447888a3121a230c93588688077091412383fb22b5007e1ef8f2c800b24dc41888f700a60014437893107ae16dc289929d0075001647b805307f620c42f785e30022091c00c8243003e082c77b8e2711b20f441f1867d1156001447383e706460e2c20087a32122354468c8c1d183e3e12029c8f7118e0fa418f88310bd2178c2f8824900a608341fe879110363b5416c8f1b07c60b840ce837d11b221bc88e8055122616f48e9405591ee429436688bd1092239a029c931118e23dc0918890807708e444840359d9600d201bc52708a64a8a01ac5bf1aba37ea017c11b022a009c0e191d880570de41bb83ce8053054402d870a802f016c05387128003005c6c380011ac600a423a8d828053005c0148001005612640158c710002358c00b8d870bf600bc392872b1cda1fd42228036805f00ac6388029002e361c0008d63005e13a4225844f1b06334c0298ec51eba33ac0eb81df102633f2017c0011ac600ac638801700c6361a015cd47002e361c0008d630e36360a014c0011ac6005c6c385fb00ae00a432582dd1a8d00a602c8d6d00ae00046b1802918e200bc00b8d870fe21fd4718872b083e12ac01a8cb5007635e43b380851b16334c2798d8d0c3e1a746a380011ac6005c6c385fb00564a9c1718f5d1a4a01147048cea807700a463887ef1c0201646b680571a8e00ac27484e7051a015201ac0171b0e00046b1802918e21fc471887f50e5601646b680351dfa00ec6bc40598002358c0148c71002e49546c34057805231c400b8d870002358c02b805900c749546b6405780ae35e40008d63005231c401780171b0e1c9c718841f006a1d9c2558cb51b163ca46a3405980ae35e46ab80011ac600a4638802f002e361c2fd80852552334c67e84f31b1a187c34e864b0c8a1fc465a8e311b063da480a8ceb1a6a09147f940579aae00046b1802918e2005c6c380570fea4aac6b6872b09d2334c02982c91eb9015e0008d63002e361c2fd8eab006f192c01b8d6c807713a46694037802e361c30f8c308057015c0f140299a8e0164014824f1a4900a600b8d8700561fc4014402b8002358c01d80171b0e38c4727841f060612ac162802b0bbe362a015c0171b0e00046b185fb0076393c12983031c62108420f8d470c4a08f403d840b0ece19d425b86730c0235e429283270d56051439f8133132500a60008f191ac5005e01480171aae0a846a34017802e19246924017877634d402b80011ac600bc30280170ed633ac01587270e4a38c47278e6d12aa094c7a782c5066e0cf401b8d7900c613a44048d6c80c7363c30482c50002358c7a884ab084239b470083bb1a6a181411e840b186630dc66980550112362c163866d09ce35b43168f710ed21fac17a85230f3a1aaa02acd351b1a214c7a540378002358c7a884ab077634d46a38057005e12cc2588cb51b16011477482e31b1a3a0c669402b877634d40008d63002e00bc03c40178002)) (q (ReplayFast.packedGroup 6 0xc9e19389330b8e066c2db891f0af6161c2c2892b10ae241437188f907ae0fac49c88951066027c225851b223e3b8c24b91e109ea102e30582c6864f0c9c1db83af085224ac49985c7033616dc20591c711f2067449c88950baa20cc6fa87dd05b641d448a4429864e0ebc49985c7033616dc2bf890508521d6c6fa874f0fba086c10c85d1016a057427f91a90c0a2452214c327126615fc482858110ae0edc2e3840b045e421c0ce855d11d20fdc1cf86e5182e311c2148242864f24cc2e3819b0b6e081c208840f0b421d8430483270c3a421c47486e50d861afc121461d8336081c2078411126616dc2e385a10ec224ac47c85d5033a471a304c19b040e24cc2e385b7081e10442d0875702ba37ac47c43278aa224cc193891508463bac48285270afe24aa193c19b040e24cc2db85c7064e1f7c302d0751271180612a87388bff1b9c36e80568bf702d4334925c8bf30f5c0d385c9206117ce25090948be314b445245ef836a471a2f4c42f08620b1c24181231c7e42922f1c3e9223912c62de84b08baf112c250851709e916b62e0851d0416128494b89230b5e041c086852f004d169e105851709424a5c2d789230a5e03aa0cdc19b126516362df84a12322108c28b852b09b6248c2a680eb089e207a2b1c3e3043b037411340ad843a062c05682d9011201cc7cb4233810208ca2a4c517214d0e1e1c3823489771b1c85c419b90e212ec2a4819a8a9b034c07280268a93247c2d985870b0a15ec42b890512561b8c95d889312720e4c2258f9b0a5a40442bb88e9033a13c448d8507122913c62e084a10a2e4a5c491914700de009c16380a91da512ee105819b097624542789041125513c62a4885711f212ec48a9061106621f445683d509e215fc482907f11b6122c44990d5104e232484c88e88977152442b84f1030216fc25d893889e317142e3892b2576224a25dc5070b6a102c20784f120ea19cc3ef88ad0f7a0f8c85d84ba8a93162c2c0890501de24aa278c40b081e16d428390af20e91326211851d13ea136a246c4c30ae1119e371833c807b02a40fe8f8f007a009a1bbc17f0f623efc13981b9011a07f2056c5270b7e082c11a85e7015a02020cdc87103360ddc47c440d8822103c10485c71e690dde2058411126624ac371893906ee21ec43f87dd0fbe1fa41c48df50f061f1c3d5840d11264294343833d1de2247c46485b30a7a4a7c0ae80f51c1a3c7442b8de911d11036278893286ef1b8c49984670b8e0cf448f85b306ee0ebc75842dba0820b74108820f1842043424641a182260b720cdc87103420b6c0cd840b082220cc48a89330a1217142da840d02ba060448f928b0a79103649985b50b8a1424205840f081a17343ef87bd097602fc456848587c6087a206c9330b6a1714284840b081e13220cdc1a1081a06041118fd5077e0ef406b80cb090a24cc44985c5033623a41cf85478a4a150604e81fa8a4b06b40db8272890b43d42778247046510360d0840d090a05f40b8889309de206a242c8930a4a035c06584848a4b218c10f4485848e4722206c2db126610342d985b51211103649985c9081a1f742e7440d8b920824208840f18561e6a16dc1a10b82103483080df044a3f248f383bd1266121416d44ef8212040c01342db85b6224a242c5c502ba082448f8c2b090910360d084ef081a21f449985c5106623e445683d5033623a447c909921aa2322277c40d1126060411191e709dd103649985c5081a224c48f8f390b6637bc46d88ad07b2331c47488f907ce3312206c9330b8a247c419819b0a4a23a20cdc411081a066a292c6e50b6617142e787dd1bea13c686d8ef1119113be7ea83bf01a643d41238027077a3e3c11944858816104420785b3090906860d08856896704247fc43778822103c1048f3483430ddc0d0819d1daa224a241c4ef1cad0dde499840d082217142b1871d0fc216442e785b506ee21c4241891f1126245425988330a2624e2277c52b01d512ce259881a8907120c47c44e380e23b9a26bc15d031605e40f7819d0245132e2788edd01d512ce08484b2899302d425d87bd0f650dde1bb8411081a24cc44985c51f2a1f743e58563033a3b521bbc411081e08242e481a106ee1f3c38e8761045e0edc3e985b3126513160d0861c83e701fc0f944c3903613cc91944b3820601c47e444b18942396c2938211041e129c0dc84551f2d129e03c802708621532246c431004d066e0d390870336158a245d1e707fa046a243c3891f6912163e4853c80db010c03680a4890717241bb819b24ed11a60b8824888cf224c223c3fd20a220ca222c1a31179108616c84088787142c1e1441f865244b21cbc329072e3f3a1e1c40b081e44542dd884c87771eac41a43938dc63ae21bec09f03f90de604f820086ef104420681a10ac50dd6194839922fe02143c9434f8026268a1a2c0bd0d7649d21a1c7cd0e750cee01b85bf04160cea19ec0370b7e082c29385710677115472d84a709520012193c40f08221e62185c3f31f990c0e032845d1dae1ed421042f5862e3de2177c65304aa37cc44d8f8d057a1b0402b4191804e06440cb80d123e50b9e6f7851e85c70f8c11242e18a263fd216fc2df05c226a40b689e885c3058c0b38a5685bf28dc4e7816516d900d632f8660800b001401a402f800a00ba16ec005110d) (ReplayFast.packedGroup 6 0x1e761f18571043e14bc40f806f0b311e660a988dd0f2601dc2cc87970986392462884f3181d1e5e105851f0b8213923c9c6e30ae21d1407482d90a3e207a210c6e307c6112c75c91e10b4614bc27882e3032e108422591e10dc63b8c8d087918d1a0b1c32886c507461bf23c6c6e30aee1d842ba84550f191e3e10585c101d21284459478d8a5e1d923c0cd6f1ab633844758d708eeb144c2848bba8ee725842c5893e8ed3267c4cd8995083a16143b4476d932e16144c8476b92c216144b147698a02373220fc399083d1d9e4a68587133d1d962cc82e28ebb1d747cc47618b4615d23aecf9f21dd1d162d182e28e7f19e433b80568e271c4c013472d8b66267a395c4a500e11c9e7f885908e4b1bbc37a83568e1f0344387471d81d614bc7a985728ca3194432a80568e37114c37385768e3316142c846638cc6235a2ffc527049e17fc38bc42f25211c4e5e08eba8e1f038c04045a58b4a02ca386c2b9062e1c3224acee3092a46e2386c3e3225d1c2e225882e8e0f14b475c46ff87a6242a19dc527067615ca357c1b90d5d16660688598832f0f8c2d1852f05c6102407181968dd316cc2da8ac28dc3149c2de8fa28dbb11542bb469d95622abc28f869c8d77140438746af835e009a356c1af02e207fa34fc44b09291a762c2915481530b9417486071ef501ce3248ffd036a15dc8a78eb700e6168c01380a905c511a67fd83c51ffa06d408b824908d23f1a348c3e311011a162e3872321b519d61b2891a8cdb09dc1cd91ba889b113494246218c421fba330c3d711750ce63bd83d307d20ad419c91dc8b33038c01345699dbe452c28b8568897f06a43a2800885a70f5428985b5017e19cc33090750b3212fc3e187ab0f020b4a330c3d50fbe1fa43bd87ab05a70b4c1d986308c13059c0f742d3817e19cc16945ef872a0954194908b111a186489c82bb02ee009a1fcc6890cd61a8a1c2c7e907a6245a064c3f90c920e140648dfc870b06ac11b435986b226840198bf917962fec2898b1d070a29ac2f785b70fda2b5439080f507ce3ffc5d1438597f22f2c5fd860916a2144c1ea823915aa171c41a929d1bf2484c3d085b301ea2fb46fa8bf3094217540c086971de213f40ce8edf0a2e1bd41c282008c130fa431887a10f461e9c6fa874f0e7a436c8008ad514d6122c40d8bed01ea02fc825442587b6086a1b7c6c508490d663048bf913422fec2898bcb06b2198425582c506dd0d665fc8bfb17962684304851306b2198656a88af1bde29aa1accbfb179626842898b5107d237bc53583d7080a1ea43e08591105a05741068359170605b45f986471826197e361818f858e063a1acc03306ea18f41d2825506b21ce4051927c8c1326840198bed17f216d45fd85131796182456a920f01ea03e45a883170d09182630485e30c9629aa2f0c5e11e3d193603481d48c970ff408d864987c647ba323c5510bd3395c2958c1307fa17a2322c4a11de21abc2d7437587be083419481b307ea3ffc880825306e918ce3d7900086b3095415686f706b118b63798657058e4292313c84517e518460aa87d0833719cc3084029833600a200bc19b002d00260cd80088c4b066c38c45db8336176a310c19b0fd50c160cd83048c3f0fac1f48a8a8c3b01fc89f450580fe14121f6c19b07da1aa435286211be240fa1f6c07f22d900ce0198bf8850f0f8c143436fa18e4674587411587da0dba019c033134227ec5e58bfb022a431c34b919d0c76426458e915917da177c5d1811f0ce602fc65b41158066268408a89fb17962fec1fe8b5107d218741f1861f0f521f0443d82872491188e25491608c3f0ff41068de9080e21745d183891706007c372879306520aec87e81c28c3b2f2c5a883e913422fec28989fb163a0c7c31887a90f8221ec2c58bdf1c6a2fb433980bf0c21063e37790a4822b2684019820d13f62f2c53585b717f6144c8048b8307fa3b5440d915301ea4b1c58e83df031e2d4415c81151c2e002c785418f8a2616dc1eb881b01ea4b1c58e83fd13f640245c183e90bc64a545f6816517e6128436385bd031e0e641d8460984722d42019c03317f117c61c790ac806717c44fd8ad51796171c01990991745181682f8ba28be3268456a8bcb16a2171c1f590db1bea1e843ee8631163a43541eb83d314d62e0c6f78f8717da492490385090b9904a609488ce8bdf171c5358bfb05c22c72223c0c51fb9056e8a88e0f1f7e05fc2d180d1048e08dc1e2815b049110a63ae874888230e9487d440f87d21c421e1d22920e90c9e13991b083370c9c21483c30dc642940cd88f907ae1a5c2bc88c8878710a419383c311f2245420783e9233a2322207c19b004223e21e1c3271266066c20785c511de24948fc83c31051103e0cd89330b6e081c208840f0bde1e6c1d785f10fbe1d3c82284468be3066c49985b70ba21424223c447064d17be193819b126616dc3ee85d10a12111a214c42910ae1e8c3a7819b126623e46f5815d0f521f0419385b722123d9c49586e3214a236c2d0d15d22520b1a212c263084910a63d487c108520c9c1fe819b1266247c9498ffb125510a619385ef0f521f043d1874f064e066c49985b711f224ac1eb8dd91bd6171420c80b502ba174448284ff235224548228446864f0c9c449440d8be2015a193c19b126616dc1938c2b0819))) (q (q (ReplayFast.packedGroup 6 0x6e43578bc12399001e4ab91a71301000e00a80d1000e45cc2168003089640448f089650dc64194771819d008a13fc8a3840b0d1a0b1c0fc86510daa1242022c5c70ba2246c3ee90c11309000e068842d002a001c00180d5033a45cc4b28fd30872171c4ca8585131625644ce897b07ae14342074003885a001c4cc851f1ade1db43b580d1000e45cc2e385d10fbe1d3c3ee8df5184e308c00a8d6f03ae0b142ab898f0dc63f4c90785d51f36000407a805b033a42842ba82a30a4217643cd880d102e127c39787471dde06a46708deb0006066402280c7195510b695d801485db0bb4216845f18d510b66b4847918c90bb66ac8d5f08da318a151c35f06d238cc69641c981d6049a073c73f01ce13a427984dd11ae10cc02b40a381ce1d842ba81c90a5a10cc39f80571e22139c46b4007800e005405180d483cb083c88c40d58dc615dc38d86e30aea14b439f85ab0ec23e6c250845501aa049c07684e90e3a3a5426f40d58dc61c6c07380d503931d842ba8fe70a5a1cfa06ac043009a07f2051c015036a001c051844b252e145c8f081e50d5e03541c981c18b460bda051c0d1002a06d40dc81af000e028c0e4913103ca03b474a81990382478437185710b460bdc2758709077a0b7c151910d053a0a2421642a385ca0bb414782a3085b190439f42f7894213d476982c683cb3f4c91a41c983ca452a051c0d1002a06e40d780070ad615bc2298001014607d404c86af024e2f0406a84e909e61c241e283bd05be137439f86b30dee1e4c3c040a38ade15ac0da81b9035e06ec051819903830e9c10240a388a63f4c0738e4b246a314427388d7074e095c15686f70cae015c90886b2800f005400386e300c101b669d84431a810186051870b0cb20e9c1028f310df900e667a8557000215dc71980391a59001e00a80d10a3e26642ab86e31fa600047cd800719ea15dc01c8d2d1c660fdc1cf820303fe02642a2403980c218ac1b485d9102e1ddc77f40078b864aec28f89991ade06ec01c8585169a01b495780071ac901b6612856b1c6616bc7a98d2d09da1bac6644039833a170c92380391dc613dc07a8e91045a32ac50680bd157500e6612856b1c6616bc7a98d2d09da33246ba82f7167d0056068801500da112c22c86ed0002303c346835f032a155c8f085d90ca20b1c40688150faa38c472787b90fe600e46728e6f19bd00e62fa845900020e7437e86170c2a00e46bd8d1f1c0a353201cd01d0072357a036c0d1002a065426786ed181e208c349878f00da15d42bb87610a5a14bc22a84e709e60b1c39f812708661362036cc0f0d260fdc376900322d207240e0842d00da13cc74a91e10ae20b1c2d18ed280db049c75780e718a242cc036828f053e13748dd873e885b139c27581e58f22049e38980d5004d0056093844b08b203440ca82c50dc63f4c8328eb91dc647840ab819110364a5c37891a1039613fc34682c700d219442fa8495002a3d842668cd719be3a04629419195a2429407584eb0d1a0b1c21686510921005692386e320ca3ae40ab819d089647847718fd3032a206c8d081cb0d1a0b1c00a80690ca2064424a8f610c2a139455081e518de1f3c66544e5845a246c07c8b3083cb2a8463781e51379049e0688195024e133e4a48ce3099b24f44cf42df9eb23ea417641918f6632e2093c0d10f1e1e4c3cb86e300023f4c2ab81270aea15dc2968e3308a61cfc16f819119ee35bc6978d7d09d2139c1b4862b199635fc2ec865b05ee1a2c40742df9c66065416f8ce119aa336427484e706d232e467382f71655049e3c787931fa61b8c0ca8ad11d7a1f246658d6f19c60b7c267857102ae072c0348c690ee2049c2668cac899f30a403b84e5014a133c63487cf824e32b23e4cebd1fa62b440ce878f0f2648c43718001032a155c0c882df19c232e43e48cdf00be3b5c3db87d50bb2246c56047c9981601dc27280a5099e1ece629812719351e5e371881b022e42942618ed50f2202023c9c50f0a262f8a3c8c0e70d261b8c8f08571058e1cfc219910c8f1f06544cc851f19c20b7c6b781918b0a162c4fb40e3903642942618e39255e35bc003c00708ba356a068c3e30322038c29385bf20de21f40c0875d044e03443c6c6af1e111d961e9840e8c17182c21f474585722182205c44b228e447c2058496890b1e3c85e443985aa0fac173c3f112f1038e0c8843905ce038a21cc6e31f361212071cdef03221b8c7cd80e30c9210e4242d10f072616643a2443988721da20c8c191090a1e322d3c5c10b4d13f60378e48890b038c37184850eca112c1c991e11dc6168c171819705b21e4427e476581c61b8c24289490f261e5c3c78764890b12142d18eb9217a1ebe4a4879d8a3e1d964cc8d6e81c70f8c07185bf20de471c0c881810d5e03441134191a38e1b8c293857100ee16fc8bd906f07c612140bc8190890b0f8c20440e38dc6038c7cd84850aee1d8422a87648f33171c906469d9766483c56044858dc6038c7cd81b90b3212143a28eb8890b1b8c0718f9b037216640ce92bb090a05f40fa86af178237bc7e0851f13320dec90380f518ce356c6b7822d08ee2b02242c6e301c63e6c0dc8599090910864cc869d1565038e371878d08421e6485e851f13321e7403b87af01c63d8c0528ce11ade319c7268d5a8f5f1e3421087990909) (ReplayFast.packedGroup 6 0x45743628056832313cc008406d8ad606a48f0845909ca155c371839320ca14bc0c892050d1a0b1c32885f500d906a62b584e50ade000c28f89990a6e0b9400185df022e3b540408557035215ce8f0862c8adf206c2b584e50006147c4cc8537103e3e9c72e85728ad7000c272844b0ad613a44cc853709860b9686e82e48ad72cb427284550896000c4cc85371f4e4514859454588f2401229bc5df123236ca267c037000906a66b88d731aca06a426744ed8dea15d2272c003063d03ce07985ae89bb38cc24b44cf8bee110a266c2bd21a1123e0dd848e893f2234710448f981e1bb42474491981e1bb438382c6837f08dc0df80ea891b183c1a240438922010c24b44378a262fc2021c04324f1108628b873f214d0f3e3da8f5083a7074c6298c6103ce31a21b7c5dd1c590d8e2d580f28697161c5ed43459efa0ba2181c255219a3882172d14321610b7e2da89f2858b271c2c289c4845b1704074912503333ea471b406f9d2a01bc36e41978b461d847c8857083270bac30982e4824f149c0cb40f3a37a0f3a06ac0270b3202ca068c5b51689031e15d8622816338cc379863523da15da052c5b70b0a36aa051c32302c60d2a022c48108ea320a01cc5271e5d00ae59c90db156d000e7e980030056263a001c003007200ac0cc80a5000600e405880a325761ec4068923100560f7c06a819d0372011474a8ccd01ea48d416f822d155e2acc2c28d6f0e4e13a403d87708163000c1b1849e814b144c2878bb08147028c01cc02b131e00ac3ba80d1247200e495d8ab90b8e17443ee8df500c3436c59d4039807203bc00180d10dc6457424686e320ca457416280f3060500e606892390dc600ac3ba80030a3e018495d8397251e00e41ad819d0842246c2e38a4317160d1459440618dc600ac001915d01a21e744ee80c7238e038c24680a480573f4c0154045874a049c0c191108057011401580d5005606e40688003008a01840cc92bb0dc21ec4371915d22e60f7c12a83030306237400a81270cf21cfc7d480f5058e114c058877109fe1a72015c0030dc601141ef81930a4e0d8c36391c701c63bac3ec817b005507061f383e912ed0666371915d06de4a5c28b90650726112c0378e950381064e02280a381a2000c1b786e322ba0e8c18180a301e60ca421b40a38dc615dc38d85750146499a079cebd01e50116371800303260e5c0308045251e0662022c00303260e94874910f22ba0184068844b20ca06740da9173058e02c427f804483330e9428f92530ed1064e37181930a4e0664068806122e6471c0ce8eb913321e743b985c70e4617520c9c0610f5e000c8ae8193091b0ca41cc8437a1fe090a0c9ceb90a5e41940cc800322ba034475e819306050666246806103321eba1adc4370c2a0d6a24ac6c90e2d038e293857100ee3b1a030c0e300c2127c7e98494893f000c363852707be1b8477587d902f61b8c8e3857100ee00ae5e080271c9208440159136892b034407180610a4e000c8e386e30ae201dc1c986c7014a0ca496540a58a3e4a3c0524363841a1b1c2938eeb0b7a4a443ec8ea50cc61294040836281c70184063c5270dc615c422580c680c33f4c071806102520f5c24a85791521125603087a30e9e37ac0ae80030dc64574181c3df074609548948353058e4842071c239092a0184001830301c61f7a181c003083e18f437190a51036000c20f915d058e0b1427984eb04c61b144cc835b1aca34746bb85911ab6000469685370605038e3a78deb02ba1b8c2d090a480c3018406880e3092a127c7e98a32893f1f746fa90db142d1256001836fa2ba1b8c40d90a5022e13ac34982c70e7e1b1476a925f0101038e03080d101c612543ee8df50dc641940ce836e892b038c246c003083e457416244398a26142453042c588961b8c40d83fd1fa641948a78ffb0321038e071806101a2147c4cc87e90f561f746fa8003058a155c3718001080e0e2492982551ab634744aa87630cfe17641b2836f8baa285a071c0d11332038a030c0d1246210e4030836f00050186068848d0872125428485d10b22171c50885870dc601844d34495941e171c2e8851314c1123600180d108721234531836fa2ba12842eb851708964a1434682c70e7e19441b7448d8a12164453385870dc626bc0da90648873034491880d1091a10e42878a5a887317442c885c7087112360688495091a1424071c6e314b6147c07144958dc6206c85284f310321e44075448d94aa29742878718887328442c28a0c885b16dc52943a98b6e16cc52543639d8e1b9c2ff42e7975a29248d38b5e8547487c8d341f98a121a120d4cd651ae2117c2368d5b0086319a012cabd0b0e26d2001c0030a4e0e4c00191c7033a149c0688199035212c40dd89990a3e1b8c7e980010ae238cc91c8d2d004a01160228964804b07e42e3822d1236174407c87e9165228a43d5802483f30e9c6a5836315462a0c55285e3141106a6293835d035241042de83cd0792153c18087090d860b1a0d4c79d1332149c0ce835d1fa615c491c81a90ee6171c2e887dd1bea08bc2ea82e6835301dc91c819d0a3e26640528c0f09e633240d480f90b8e17443ee87df1bea1d3c11785d507522ccc8228a2a835348e45508a1724b240244de40a59d7a2b440e580a5003a48ea0ccc527018f1b8c2464015835e)) (q (ReplayFast.packedGroup 6 0x431c209863d095a04545c78bd1034609541d184b70d0e1a9435186430cd20ab403d813303da02d40ae82f8896f0e8c85286ef1e82222c1fcc18922790fb65d481a30aca3864290904f1785045686385b5024a1b542c085090b8a17343f082830fc61c7c10681150d9a429434383ed0b7e41bc2658235033a23d459d8b8f17a22da41c686d10d9e0fe493186a50d463b3c2fb8620822b16d42c085090b8a17343ee878b16762e3c08a8b68895b104c09286d50b8a16042da85090b9a1f7c3a783fd041a12b440d8ed522a60f7c08b800b1e16006c12a83a311190fb62da85810a1217142e687e30e3e1cf43ef87c70fba1f2c47a8b3b17a22f145b483f90a4644ac0b386b90a7a1a9435184b710820fb407b8e990ac1104e37290a5024a1b542c085090826206a08ac1a302291f2612a83290e1a0d4c0c68ace8e2716d438947afa10e2bca389c5c50b021c4c2e7479da0ee2b823cbc7af097316d43ce85810f2e426425c430f82260c3a12fc25f02591ef63398f88861f0c6c13b830e8c13068c30440599daa206c0058059043d0b5e16b888c8f6b2e248038a6e8f671dcc55c47afa3f2263a3cec06d17951e5e2da8ab90ee62cea256cb69200e294a10bc2070a46458c10b816509591e4e2e38ab48f230e4443f470d86520e5412a835323063d0213dc0dd063a0e5412a8e21111a0aec128808f04f63eaa17ac3cb07820d5a168c0bf0ce61a9c16890e1026500be386802f05e90a1e1fa8286895b14f41d784ac8f1f0974042478180ea073234ed15f0d391cd618287348eef41dc58e477387e247523b8c38f10fd1db628685908ed70f9c1f58aa483c3485c1b58b8a83b30f5c2db85c707d607842e7886703b20b523b4c50d17551d8e1f583d50be10c261c783088c130e34304470b8ce61c2a3a4c67317a11c2e1ea91fd07661c2a3a3c3d5242501b67e9806c8e870fcc743472f955a0e3c92591988e4f0e7418d827701424612389ca530fbe1d3c83b8b0483c30f5c3938713180e1d340f090c08e4f37ac1eb871303ce301a391c83514311c5e33985070e2e1dfc7dd47178b6a1f043cf8fbc8d071f34341470ba0ee03148bb45058b16212c282467f817e490232dc19d0c1f146c8ca4555939620e4593448d811e0532181c48d0605133e3398a80858b0b142c5858716790d2e4f5858b069513062e383c287a3141c284894a867b082c2df833b0e1646340e284a9099d09f61ea8b1280db155413e84ff0c1e196c38b806d0cfe010c371871d067a481c39184c107220f442c5925687a30d7c1e882d4898313045f847238e460e3c5cc850d17211c8e903871d09821c8c2c58bd68e470dac5cd471d958e143455d41d983b221ca2aac60f0cb601b433f87170c2e48e413e85550e320b2c5ec850d0b162de456385c70be20b542768b988e3329842868a548e2f196c4f944218942108206acbc101a917be1f185ee8bf30fbc2fc44c98b7a1322193c00f064d0bbe1d182ee8e2716dc493453f8b8a14fa32dc4ab0cb51c2e10591de81470f6c05145e9841a17a2336c3f30cd91c1e1ef8fb68d230e8434846eb874e174a373c57b22cd1b56001835885eb0ae417a42ab87e60aaa140c3f305010ffe1c583fe8a7f16cc29f46c987d640c234ec5811fc11a2e1f582d48d0716dc2e644c18a1a2aec2608bd28cff0fa41f58a868cb709f432d86638a0e14045f1465b84fa13fc02185070a1213fc37189a502221bc2311c3e907d62a3a30bc3d714c518562db83d710cd15d61c785748c1f2ef413e85550b3f14045d9455584fa13fc036804388964784371839320ca3b8c2978527228e102c34691490ca2010c34144b995720dac5c7435b8b6a16cc5f3427d897209f42e383eb06b603442e887dd0fd237d43d5822f033a272c82f885d099b2cc44728b2686b709f425c835b13e61b8c2669239067a481a266c3eb0b8e17443ee87e91bea1eac117905f10ba0f460ce8b9b11ca2dea1adc4b904fa0f442e385b50ba21fa43d583eb10ba1f746fa905f045e06748e386e30d0a0d6c60786870ba21f743c1840f073a0eac8d5855486b741942da85d10fd21eac2cc8af916ba261c5cf8b9506b6161c20e831d1b490f461f585c70b6a17443ee8df5045e06741e889db11ca1d944ea43d187d6171c2da85d10fba37d4117819d238e1b8c3f487ab0d0a25342cc89c3033a419437f89d513ee27b41ad841d080e0d9418e8da884fb01b454884b900da26f413e859f15021fa43d5859884fb000c1f4859f0fd21eac42e8de9080e10145508aad07120f4418e8329226e09547a08c0f04fa13340d4459f8b22162c2c38ac101de2b3a25cc4b9167513b60ce88e48973485c03684b915721a144c744b9a42e01b43078c0f0d0e2ae41f885c70ba21f743f18df50e3e08bc5de84b917a215bc58244b9833a471c376906513ba171c2e887df0f8e1ef44f38bb3238e23941fb86ed16d22f149468167083a294c29e83e301ba167c29084b909da19a41c083cb063a0baa307c60f242e171c2e887dd1bea279c3a48b8e8c271d0c004460f80da2ae22ffc51b222517765a2897d15c20b4c5ab45aba50e10122d2c165105916661f486308aeb0f5c8cc456f8ce61a8a040c081046d15ae1ea8e7280db400c8fc806c8a6f0f840c4821e89cb0f9c1f48b3085cb37f41e385a50bcd010637c80408353) (ReplayFast.packedGroup 6 0x2c848ee90eb0641141664a802689f7027c70344ef813a0c6c0a344bd8a0612f2182c305204d05ce0b98183004d12ce0ce913a893f2f3c24f8a6c803312cc58f801916a512ce590841716a9127e24f9099216e47f4590449f89662c8224ec31d04aa0e8424f42bb85763eb215bc49d0d1219ac15b865c899746cc41a4241847e09043ca44b98b9212de8788404896712cc59b870b16a512ce20b926b179912be3b78c811bd912367dd902f0ad511d6086848c86bb3f4c778835d0dca177c4dc831b1a15118e37282428883421c4ed443787d20e2c19183ab91c615aa1b8c38b0bf10be62dd8dd884fb34fc6a084751a7108766e78ddd08ee324210bc20b07c61d12044c08901ee01b402c80330b022e6c4cd8bbd071e21fc5f841e187fa3b548a989ac80b3085c04480f700da0be41f081e107c20ff402c8ed522a6206c855800b1e263bdc12880af0e4a42920f0cbed0b8a16040f0876b17360e3c564836b0be2118c2d8827d02ba087217cc2f9247203dc20987e90f560dc4531857517790dc607b808917350be607b806d14be47e41d5421780da085c04480f716f60d645cd8bbd0dfe1ea43e08436842f47e417c41e183c22ac2044c06d042e110404484af06b23e1c07b920708261fa43d5837101ee2ef2257ced50966206c0de8273095b14dc27740898882085c07b806d0dca42943438bed0b02022490384130fba1fa43c187ab177a12b47c1881b01ea4a7c5a240898b0202245de84ad96f62fc43c8899a88830be4194821707c201b437288e5226e0e6403a81cd1d3e23fc8bf86c1048510de2c084130b2210dc91b42f981ee01b45f682f92436485c45b8b7a87572edc0ec8ac4842f03dc531923900da03dc5f684130fd21eac1d58217177a0dc6372801f05560dc210bd23900da03dc5f684130fbe1d3c10b43aba4720be603680f717da104c3ee8df5159249dc5de401f87320ca410682f9003e0af487f86c104890dc6589859916890c265898fe91335085e7b38b7a824337dc2b541158a0e2f42044c4b3100a040c04484e300e20efc06b827303863e7207bc5b500da03dc3d487c108260d648fc87a90f8216d420984ac81ef01b408a80f70b6a085c2ef81210b8a160420987dd0f161f2c8fc83ab05e218ec77886972132067436686f30612159c2838de10a3e11643dd837115f20b4c4c34371871e0dc21d5c217022a03dc036812123f216d420987dd0f0616042e284071bd20e4422085070bba0fa420783ab095e166457c44af8dca42943438553120e46ac89b444196ae1664591430996460c245d4421780da045407b85b50882104c3ee8df524ee1cbc84c821688832c7441a8ad4842f2a040f6c599152103de2da806d03da03dc3d487c1082604868fc835881ef01b408a812103da08a48fc90c706b2160407b821706e625f41fcc7711661085e86391f906b203dc31e82290b0217142da85cf08821f8c38f87dd0f060ff41f184071bd20e245d48b5d0a0e095410b8687214a1bcc37782ad07f223fc8998122842f101c1c4929f0d4a03d43218235211a0ab207bc22923f2431c2c085c50b6a173c22087e30e3e1f743c1835f050e1b942f790a50d0e2c9c5bf8b891306148c283840f253e154c35283af075a03dc10b8f35095e1412220c39110ba0fa41b9887f12f907b609081150b6a01b422085c50b02173c3ee87df0fd237d43e387ab24ee07b477890990dea460455641ed83da2a42220c3591f6611043d487c10959110630f885d088212b65fd90750b8e2b52220cad50fba37d482f85d5033a2e0c4728ba283db0fa442e81ed1bd22ab2209c5c5234507b60f68aa087db0f541cac507253909d66fa860515a9085e1f4871107561a8c17d85f704e901661f180dd00b107b61f183950f91059628387bd0785048609081150b6a01b4912816514d617142c085cf0fba1fa46fa87ab24ee285c8478a470dca429434b8361146505960908115244a01b40b285c50b0244243ef87e90e9e1eac83b908f03da2b8484c8af883db16d41b04165a44a05945a8909903da1e8c8478ba283db1d3c3bb4165a4d62c72090c1150b6a01b40b285c50b02173c3ee87df1bea1d3c3e3927703da048410b90c70825085e2c085c50b6a28cc10b8deb074609545a6815d16290dce56d90c716ad04861ef85b50b8a16042e787e90f560fa409083fd07da141c20783d7080e37a452383890652095417c91370dca43fc30c83530d820dcc85243ed925229ba0f6c5b50b9e1f7c3a787b503da141c84c83ec82cb16d41ac8a6b1f662d441f482cb105a2e0c0ae8165023e2fca209c2b9142e44546ec8965016a0c6471043ed87da28cc3b28a4087db0f5c207855485f3083400f839904aa43320f6c7e90f5607b452386ff148107b63f487ab0fbe1d3c1eb8f67211e2d72090c5b50b8a16042e787dd1bea49dc3ef87c70e9e285c10b8deb1ece2b3c0ae8aa1023f1b1c89341158b6a01b43cb81250a1212e408a83590b8a16042e687dd0fbe1f8c3c587cb0ef61cf438f81ed05f20bc409086970c763bc484c9159033a42ac00586cd0dde047c5c78567206e110427d851f08b21eec1b8838d16d23cac1f690a300ea0b4457f42f98bbe049418f8b0517a219cc6dc41ed80da1e5c09283590e2604562da8797024a1b542c085090b8a17343f082830fc61c7c39e84b900da))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0e1ae847b0a2602241068ae109020f842e084a710fe21ec1c4838f0fc62cc4266871f0652107c7968fe302120b0c055868710021a8c1aa86692125129e2c0858706b245ec5a644819466206c07a92c688f7144c04483e908f61b5400183df003e17142c0887f08da0e241c78a470942170485e908304aa22fc0ae869d173d11ee1f485130112083418f847b07c212043ee87e90f061eac3188de9080e2be41c48f2d0dca0424343828489030a34829859106b2161c8bd85a717b911ee2899225103615e407a87a70f521cf43e081310b2207a41d18d3686bb28041ae8b8916ae107c1f480330b8a16042368a6f1fc60f845fb85b30fca33143ef83d50f8e1c34591446d8b6e24a21aec35d1349115e83f899486bb2e240448ba91bd21e8c3d4874f0f820a345f1835d22121b9c537907f17ed0d761ac86d5164640042d38a6e85230f843eb428d8b164872133c5bd094d006600c8bce827f47fc609873e827b12842de8e651d3638da00ccb87051a0e2c5d391fb072227fc1c58ba707122b6418d8b55063a2c8400c83f70dca099c53680df0b8241848f3813f208e06b40db83bf0782009c8e884a51d760a4409e86fd1fb2137a133c6e504120f4c2cc87a30e9e085408491a7016a1a4c3468bf5049e16f4133428da3f20c7400c828d0b82037c10585190942014c71b85e10b5e3a6c76f810d020e3f2403885371eb50a8628c8fad09de0522146cad9003229b4146831b16a90a5e1cf8200851b0f4c1f584010f461d3c8d38bf50b7a2c841048215016a1464250925d1c6e3b4c2f9841b1d3619f427a82db1dbe1794086845684cf3ccc292413f873e0e041df9046824317042b340978b8214da047c045012d010e37990a4803347e400c831d01fe387c02182a10cae0a44240835c80870c7470f80ff0032023c0218297008e0d7413386e50df9010e18e8e1f01fe0064047813f0286010c1ae85ef0a062f82021c0ff063a387c18d801903ae023c09f8143024a0a341ce846d073a0e2470f81d700860482236c5dd0be101162368045043911b6237847b08fa321a047c08f01fe0c741508657052211b4240c3f70dca46ec121446d9c3e00641aeca451aa1023e18e808e812f3214647408f8032023c70f81d706b9023e2408e1f003203fc0478145012e3544522846d0211025e28d8be0811f120470f801901fe13742f7808f051e025c6a88a4507ee1b94766837f065e3eb401345ef9c3e00642f78bcf07222e1a2f7cdc51b8611fc63f44dd97c2028400c848109ba140e37286fd09323cc40e944dd97c202845f084dd1d4e38ba26ec4dd0559120607f828d052e0a7c281813d1c3e17bc6c28c6d090235f2236c4e71b0a31b42368d6a8bdf333c6c28d2118da32c469885ef1df917c64dc81cf1a0633fc62c8d1111f617be2fe8f6c8a070a7c14b828d0712387c00c81d701fe04941ce86f90dea362c0908459008626e40e78d0319fe31646898d1111f6180c80f412197c217bc5f0850313fa048456b45ef992637942408dde8bbb26e40e78d0f1a2211fc62c450397722f342818bae81ff0c742ef405d80ba1cd407f423581ea070c11a45bb836e06b40334575865e05d47ce456b873e3a2a2b3c5372579159632980568ac310c426d4555859e17ec166454782a205ac00b4339813a3f4210ac74f250208542ca8338897f058425f449f8226127a2a2c17500f2036c75d453781be082c25085190b5a22ca292c5191da6090a24fc6971105123615a8599205e0b3a19fc3d50919048658f8b53024208245d491d7067d091e1238095093d0c461e5832d0621006600c8bee897b027425e4505863a051c15d84ef821a009a123d05123920f1c0d581b1048e019c7d644478ce6111a25ec31d093f472408881ab0362019c0a343478b76198219fcb53163e2e1421b8ba4861737d400b8230803300645e742598cae096415842f9826e050c78b425f857a199a081cfd50302151a00cc9ff0032097c08142b3874a0c7404e82f884bf19a412f8ba7063a02741d38d3707160be45c34285856646ac766425f998e097c56c410fa382043c0d581b100ce13ba081cfb3050a0e9c0818ad882130fdc8e14103863a206c76a8cc70c7a042408181ab0a090a16142831d1a850be61779078850b0fac18e8b55074e097c5d3889d0cf60af41428a6d07ae101469b87a307161d3c5c3910705f10a161f1906301ba1c1410f8b87049605741e9838b06460d1c70e8e7284bf0fac04e831d07ee1b9412f8a6d07ae10143d1874f0e120be405a920084bf03740a3814f09d61c2200ccbfd0032387c2ef831b1a85022e1cf86e51552027418d91f104ee46bc153866d0616041412f802680332d544ff8e1f164247e456c801901162e1c82b8fbf074a2fd405a8fdd0efe1e7c25e92b517c1006600c8ba7071627fc2ef8e1f074e3542045c229093d006670f80191c3e177c4ff808b14da2e1c07ecfbf0a4a2392045c9ff198e2b644ff86e5073e14dc5aa89ff0dca362c1fb828521d60e7c59083eb04120f4c15a833f0f0a1ffc75482fb06421a8c35080fd0ef2140c2fe808a867f0f4c3bd8715066e0b3a142c33513fe02745ff8c3f067e30e4753829b050a3114625854518750cfe5ff833f0682304462686f71e6222146248c4b09022f8229bcc4116aa0fac10483d307ee39cc3d087a30f06) (ReplayFast.packedGroup 6 0x37d43c387a1253d10ae293844b0a36027c249842b0f1a12a408384f6875f112c04f92970926043408383ae8a07141c3b4419b963a066c5f644df9f2a2fda26ec513156e29fc5668a150b661d5226cca7d100e2842266cacd0a26258a25fc3d521a912ee0ce815d0712150224bc1d1164d06ae2c281aa837f144c0df4427830e0e9437085d3251d0cae0ce906484b70e9437185770dfa3fb43b084df09b246246eb41d18656096c0e88b3a875f109c01341d196ae074430081d120c628cc2db801f15220fac5a683af16a249bc25d82d4875f418c519915d075e2d1420fc507115d0ebe2db85c7075e173c2e8858509fe2cfc25083f9813e102a1d7c3d706670fac2c942d78c16125a12dc32b03a2007c12d81870d8e415c04e900f033a2a4459d8a330baa1d6c6fa874f0fba0fe483e86e1167e10645a8425b803e0ccc548832b14662d3416b812516760fac46285c704b61e843d18df50e9e20b42ea82310a8e3762199c32b03a20ddc937801f15222cec1f5815b02fe0e9419982d4865707441d2801f075e0f7c001841f030e1b1c44b9289065607fc3268e06883f007c25f841f152112fe1d786d50006074400f817f217a2a4459d897d02b649bc5a283eb0a121d6425dc19d034e13321d7c01f075e2a4420f917b06b23f8c59890871bea1e8412d441f967625f41e7c12914650ebe00f8a91169a2b842d985c7167625f45ab83eb07aa2252199c19d0a810b5e2db85b314590b161ee9281016e086401884be84df141c0df41d183a22c9a132c537217907464e5801f03a22a4459d81d91465096e59d883515c10746044801f03a24b040ad8a9104b60b142d683ae84b7171c1b585cf0fba37d459d92b10999074604485c107c237bc7c38681044a0c7c1378d3f058a0ebc371845100de3d1a0dfc1a71235056e2d98b4c823f0f542d98eb080cb16dc03240338d620cca00fc01f00662da200fc3fd20a2047c0ad801e823f007c18f905d0c7a0ff412d811a80cb144c3f6401fa3f200cc0328ed500060ff48a9801f03a2054c1ef820d1036045c0058f0b04ca047c0df426587460b5a032c31f00ca0d6440d8033079e099425343cf8dca042400084f31a76156469f426589420ff41d885bd037f222469f406590360ff42ab806d083e00448ae86e3037e12ac31e82c709e613ac000843304ca349c69d8d3d1a72345c31580650892116c1e744a78112279a240c0f504650c9e286899485cb15ec7fb424989762ec20d8c57b178906ae28785cc8223044482891c9077a06ac0d88273064e0b94124447b96f603dc4ea4447863a052a1fcc79d16890ebe1d785810b0e2d1a0bdcf2102f6055c77543af938e15ec4e4405d816e0172019d1f900650bfe044806d13e626bc50089fb0a0e0f5c17f43758b0a1db2196c3d7080a1e8c3a7924908da171458e862713f50bfe2e2840e85230f548b8405d85f60bfc11e805c84a745cc2368cc507aa25420e0c5130a1227c20c7c57b08d9056e40d83fd074a046c12990e708221b040c7403380660a440ad81c10daa260c59385c507d2115c3258a40838300cc148815b13060a44019815b164e3acc2bc87a30e9e2bc4169900116f6122c520415b888e1b54001837502b61714106832d12fa256c8b981c107ae20b4236840f02ba15ec283899f08f6266a196c3750c7a17141968a3316620eb61f38456865b083424085c507d2115c28983a5112a17441d783ad0fba095439c8a670a460fe43cd832d0656126c31688bf055a170c85480990391115e2db83d71129111e22b844712fa2b84519851303c23fd2223c3e908ae489420287a90f821e8c3bd874f041a129c4ba895b22e6111c416830902ba4aec1ac86e708f6267a253c457094e078695d81e088af0e9422b44a78a260834912840f090348e4918818708f71b1c323429196ae0a445c4435d8dbe3a3a148c9a500660d740ad86d507d21714537911d08da2fc42bd829117ed0d764d28b8900660e941ae84579e7205fc7df8e7f10350d7691285790f461d3c591900114dd0a462f49080850b48949188cc483c317141ac4033850a25341ae82851396275428980330daa000c1ef85c505220b7c2e887e9003e1eac203838903c10fe612a83df06a63d040ae86b50a7d0636363818d224d0a4628985c509420a4420785d107ae1fa44d787ab0b8242f4841840702ba27dc45f838921f214fa148c5b70b6626bc84189f68067144c148806d05be00cc2e282c3081d0a461fe851307f200cc2e289c31fea0a444d743f980221a1c4e183e90b321e843d187a90f061d3c3e08ea9200221ec07a89af252e45ec4f6858513ed0b0e1ea89c283c309540f0428586ba022410682c313062c9c28983e909420fe436a80030b8a1604829887f08da1f741c4838f14821e0c5ae85c1217a0f8c1fa82870dca04242d7868702aa0a14733853087f3260c59385131d662bc42bc87a30f521d3c3e09001051a414c5208b710b4e0d62161c35d01120b0c4be83e907f21b5400f85c50b02261c236838f1bd2068c4ad87a5217a0a0c70843f981120fa49018975080a1e843d487830f820fe44ad847b0066414c209850d08ae1cb223dc01122f61a1c3b38ea90b2203d4286929713290fe690184050f521f043d1874f12ea21144169109133e05741ac86c723150b0e1ae847b05861b5400f858107f1)) (q (ReplayFast.packedGroup 6 0xdc24b801f05860fe44f3839705fe26f2158c65905610bfe1f485c5083a15fc25489af13da16dc09486c705fe253407084c88953155c924441d88da26ba1cbc9e71f0e26f42ab924913ee16cc345819d034e0e5a1fcc581011210741fc84a90ee6076493b92311bea29bc3ee905310f613fc286895b094209840708cba895316042e283e908da285a20ec3f9085a1eca1fccdef01110d6e4d9908713ad0b0e01b85c5092e007c161835b13ce0fa491284050f4237d44de9087045e06741cbc8e513b50d6e161835a86ef2ecc2868bd086b70d6c2db8051085a289c1f88bbf24ed0d6e3b9835a85870e5c1bb83f113ce0b0c7c389f6858717142d9857b058633121cbc3771f0e0fc482a8df50fba1e843b986e7249a166458c4377937a0d6c7c383ae86b7104c3f487ab24122ae21a5c5c50b9e0b543f481a70f56275c41a89c08613027492d42db8e9e211c2a04121821a041c090425b8e9e0c2206bc50d14b502363d8817f1f7e032c06b82730d5e02340fd425192b60894537422d85b2080a0cdc519094216f416d82dd2082079420d810d01b639aa0ccd057256a49f2073c1ab176502462e0805301be0662012c0250b0a162c4db406794fa161453c40518b6e285a01bc03717f600dc1ac8497003e019c56a80e7179602441d2805114d5039e1ac8bcb01ce418c7df80b50335039e04489fa80a30fc41eb88af105a1014283850d02ba1e840288bd4812302244d5841f13dd019e01b8359092e007c56a83f11796019c04883a514d60f5c416840502ba1e846fa90890ba9024653581d913f5019e1f092c10b823fbc95e80df02ee019c28c8053045a0aec7698251021a113c8a6406781be170410584a10a32014c26d85e10a62134a01bc497003e039c5e8803715b6096c1a586d500da48e42e383a50f620fa404887a10f5237d43e082310baa173c2e880f5033a13fc30790a1251e11541428067105a0aec0ae85368697007c24b80e7006e2f4412d8adb0b8e489486a853f244a48e42e3806d074a0fa40488eb10f4237d411885d501ea0674307928f050a20b40ae8540850b29942c28a5884b72b6c036837700060c7c0368377000645ec1ad817f074a1b8c26c83970a3e26645d48d9b0cea36da090c095004d014604f8df52562080201bc01f092e039c5e88adb00a200dc36a801504b60fa404885c70f421ea46fa87c10462137c07a9297069500de8ae80370f621b8491892250942171c1f48091253a1e8427f8df50462175407a819d09f213dc22a84dd0b8e489486a89a4806f00dc2e383e901de0a12048c3e9080a0f5c5374051803e0484048805086cb16cc5fb40ef97ee161c5004051800645ec02840e7892e007c07384a901de14e491c82250a7e48e403683a522ba1b8c1cb83f9251e494c2a583d71c2a185c5338a470a1a10742c2891b1b7e0d946ea454ba4724a7428385478a1a2f6229fc003063e24648be453981de01b41bb917b0006481c1129203253a133e283899a81df133c07783e9142e0f5c20287a90f8201b48ae83f9251e151a077c4cf00da14fc077928e899f01b41d2837722f605fc001831f09b2177c28f899924a636cc6768db11b46133c29c8ac289b31b8c1f0915d072643a42d185a9058e089c86e91a08953457426c854b0f621b8404892310952005436a44a9844a171c25483e9244a4a7420284ff0a1a1e846fa82310baa03d40ce8edf1d5e11544ca84dd81b61b8c16387611da502461d287b10942082c1f085c102fe13742d782270ada153404882008a9713642e384a9006e159c36a81212462152c5ee850d115e299a2a5c3e90a96171c236868b135e06740cf88e5148d159e1f484d90b8e12a42b380512462489494e850d17b9159e2998051050a152e2c3858513d90146090831f00a1136626c86e10f621b8c26e853f04c6005490487a90f82151e5608375159d14fe1d7800324121e8c3a79225142e086c54080bb12c913763d883e10b823fbc0bf822701a6153435786dc89b300dc26c86d502422b3c1f489bd0b4a285a26cc03724121e8c3d4874f0f8213640909225137a285c8b18ace89b300dc18f805109b2137449f896322ca253a26cc5911a7a491428b84d90b0a00921d7c5b3159d039e24b801f1572039c1d744958896146c04f8ec8875f485c1d7806d074a1ec41f885c722ba1b8c1fc85030ba21f746fa822f033a1c6c2bb8455092a019c15d81730a6f009c04a8200892b1b8c1d2915d0bbe125434682c70352149632b86fc892b1b8c1d2915d0e120f141de83c7218606a402b92510df90ebe90b831281cf007c24b8ab901ce1492131c519075d096e36385270b7a152c20d82da81cf14648ae86e3006e493424a83a5072e0fe429b8bc4802b45741d287b1006e14641ef80e70d261a3416381a90e7e098c873801504b5039e07082bb094214644418fe509ea009c22980e68a6f2ecc5c7850d0b0a246c6f183651b81125629b80378dc645743638527006e41043ec80e3092a17b402b453787e249344f38bc50b0e0b541b5819d11ca2e3a090c3e10241149600f84971572000c18f8c1920824934189c98f044b144c34240518dc60004250915d07c217042048681044a094402884551a7618a422487b70faa1b4c3548d450d8a0b1c037831287f30e4c28d85a907f112a61f892970bae03d434382310ebe) (ReplayFast.packedGroup 6 0xa0619a812d006e07441f880cf074a17142ab83f9013a07fc0ce822f1bea1e843ee8599050217421fcc3f11b6a49f42cc882d013e1e840ae8df51fbe080215cc335025a00dc1f7857b0afe09bc0e88251019e0ae44cf81870dd626521f7c26f02170cd409681d107e200dc2e2855705aa173c0ce87e911ca1eac2cc810a84df0cd409681d107e2033c01b85c50aae09bc47286e5033a0b54117857f1bea1e841f7922508090fbe1d283ef0e962bea137c335025a07441f880370b8a155c06783f90afe0cb40c386c704de489486a83f303fe067425b426f84de41f457d43f987e210721f9c6eb12d90c262508379255a48fa148c599205e0a4215cc63321c90a26265896510f62b6a140c4ff17a20ddc1e1903d177907fe04e900e8217042c0bdcbcb034e2e3a085c5c70fba37d42ea810b045d04b60678239025a109c39c86c7074a061c37581ff1c0e4a3c034828902f644dc0ea412d819e0ae41d2830907f208e41f980cf05720ebc1408a81025a0d642e284cb0dce13342e844cb8fd21eac318844187ce2ab21fcc23915720fce06782b9074a0fe4096828107e6383c2d884cb03321102265cb1d15f2033c70785b107d6069c0cc82d487e7033c15c8281025a0fe41ac83f309be16cc2658b9e89bf0fac2e384410af6136c2658ba889b70f5444a899e88830f5475843f38572033c1fc8281025a0d641f9832d07d6107616a81a715f104b606782b902fe04b21fcc0cf057205fc7dc83f884df2c0c5798afd04de2c021fcc0cf0572440c0bf812d06b20a046da85c70b9e1f746fa82c1a10e2e3a140c3fb074a05fc1f0820b06520a04944917f05810fce2d98b1887df2bfc2bd8b0086d7141c95b40c1825216dc1f585c70c6220b43d087a31bea1d3c2ea82312502016c0a880c1016e05bc08087330e810c1e32886fc857308e418382b915010d2e3d78b0085730c1c58283eb144e49fc58c9231019e0e941a5857b0b0a2c7415c8b0a8697171c06785cf05aa1f743ef819d1bea1d3c472821915f20574843812d16390c1e11c834b142e0d2c183823915b6259455c870b093e2b221a5c34b2462171c2e787e90f560dac41a8a5286d70d2c91885c70b9e1fa43d5830706d620d44c7436b8b8e173c3ef874f20ee1fa43d5883506d50eee8438ba886d7127c5de412d874a457437190c50d2a1a3c09681a9232e1bf21a5c2390696285c1a583070472033c56d8965159e15ec2c28ab915aa2b0438587b104c62b221a5c34b019e0e94533857b0b0a29ac15c8a5a86970c1c2e38fd3069615ec4cf8bf7093e0f0c5f4434b93422fec24f83c317d90c5e5db857b17690c1e1839231062e0d2c2e385cf0fba37d40928fd306b2421c84c8a4686970c1c094834b0b8e48c418b85cf0fba37d40928fd306b2421c84c8af286970c1c2e39231062e173c3f487ab106a3fdc5294317860e033c1d28317069628842bd858514460ae450e434b824a04a47e983590af62bfa196c57b16310c5e09283171fa60d642bd8a66862f0c1c2e38ff50252144c092831717850c1e092830704722b3c18bc57b057d0ae68ae86e305724312183c239142e0c1c7fb85c5057d0c1e11c8a80857f3f4c1ac42b9a1d204b20e0c5b7144d06fe33f922314f5064e0d386c882170fbc5c740cf819e0cd41618fb3019e0cd4161810b220a44dc18381088217033c36a85c501660fe408581c105be17443ee8df5088226f2085c0cf0daa171405983f91bde0e5c085819313ae250c0df89e48557144c48d4193929a04a44d7410b937626cc49f89b1075a269a059c0cf066a0b0c04480b30daa16040858c291c2d042e19a82c3019e02240598def021502ce1fd8e1307be0c640598c190e89042e19a82c3019e0c5c1fc80cf0006073c36a8581066a0b0c08580b510b2014420987df0e9e2ae46ec8a1682170ae471040b387be0ae418c80e10166107417581930216009a13fc5b313ed033e1fc80cf03c7022408285c505be28044de89c313ce27cc1ea83eb0a0e1c42067c2ab1f0e0cb413f84df13ee16cc79b81771fde0f8410589fb2492078c067427f89be0aac79b81771f0e0cb47f783e1041649241a581e3866a0b0c1f9832907321b640f1874306aa0afc013827f0f1e24ea1a5c34b06d62e3c1dd8b9e8697171c2d9924d16321d8c5cf43278a260c9a196c3f9137a0aac1fc8f3702ee3e1c1d7833505862ae45408acf07aa161c26f8539198a0f9c55688e50f0244da155c2ab14020aac1968a6f03b22f42196c3f915b50aae1fc82ab069626f44f389af07d622bc416832d0a1a0574363907d13d90d2e15583f9066a0b0c4de89e7135e04a44a688af09b614344f642ab8a6e137c1558a5314d60d2c51342ab866a0b0c2db81d9179616041b582ab171d14de26f85368a73171424f83588a6f0fe419a82c315aa285c55c85c50b0211b41f38aad05571b9415544df866a3f4c16143bb87d6171c2d987e523aa1fa41dd8af4869749dc188cdf710690416044806d13f5033e1a583eb07de275a059c2bf020a129406780b28217042c18844dd94d6421c52344db82264a5a26cc4a10a91134e8208358899346943ef42c18d820b02254c62f0c810f461ee85b7043107061e881c1128d107618c82b907be406a1fcc33504720b0a1cbc5b7135d036e2de84a1021a041c06d8561004d0bfe00f89bc8587))) (q (q (ReplayFast.packedGroup 6 0x3140b2420f893e00341d4800700a20b942e385cf0fbe1d3c1078a4b05ea2bfa107c00d0752001c24f82e50b8e173c3ef874f00a2294c0c9c2f5068505ae0068a5281170f5c2db83eb0b8e185416a85cf0712067416d87de80bb0e2c0c9400d80ba171c0069247041e0864045816b16222c5c8d3874d0e9e37d43ef85d50dce1aec0ce8b1b0c1e2c220b5c16b083e2c32045c05d001a491c107821907d608f41298be724d641cc5a5838b01162e72129d247041e05ac10c423d84320fac41a870b0f4222bc4168df50a1a05740b685d517a6067404f82010c1e2f94843839b172d08661eb85c700a208f45748aef043241d211ec5c700a209a42e785d1171220d4385850d0f422dcc5b58df50af6175432d8b74841f491c0b083d3041e287c1ca8a24841f491c0b0811b0b8e083c2e884ff047a2994142857b050229a211ed2470b8e174441a90750f42277c38c8df52562183a0b0c051147e28e41f68a18801b01740068161047a05ac58c423d80ba00341eb85b7106a1e8c457874f09fe0ce410d416b87d621420b0c25300a20584575857b0b0a2bb494b8ae682c3094c2db85c700a209a42e884ff16fe04940eb857b0b0a0dac2c2857b07ae16dc1f585c7041220d418a87a10f461e9c3d5882d056a37d43c1874f0e3e14ec0b0816b0a6a1754118805b01f63b7c34382fb047a0b14312836904da0d9c35587150e02176c338848d0bfa1a821b5cb6f252e2e0218ac3d70b6e0fac2e388350f421e8c4168df50e9e05840b585d50462086c00b88d1252e2352134c3d70b6e08663ee87df0fd237d43a787ab0baa086425d8c0684a70f5c2db83eb0b8e185416a85cf071206743ef874f1e2a0862006c05d001a299a03ec3fb00fa0c54366826906d90036006857b0b0a296c94b8a6a841f0fac3f487ab0c61003600382530019017602e820f06d6001c5408ac90e162b6a1b5c007142215ec2c28a13141a146c140c6e30de1099e54f8a73152e1c2c503420f80ba001c140826680bb0494003820f07de0f4c24f851906d6081c76f868707b229f45448599056a0fa43d087a3105a1e0c10a816902be01721b5ca110af616141b543ef80a22a642bd858515364a5c54a420f800e047c24f81ff041e41642c883d9159a2b2c286929715790f660b6882d07a30fa4548436b941a4a5c509436187d221421a1d1a715c90bd683b83d1176a05b45b042e5941629dc558836b156d0ae60288af085230144520428183fe083c0d8859084df1664543870b151d099e0288a9f001a29cc3858a9684a748c408d420f8fbe1fa43a787ab234e1bfc5538a7d0b32022c54441ff800e285a0dac007023f0144550411b87a63ac2006c0511476286408f8a06800f06d48fc8007001a266440d811d022e01e4375400d800e47e40da8239063e34f41fe811b1036147c2759159001906d60038055841a304c32f83fd00aa046a0c2c5bd0b5e129413341118686174205fc74f0e7501560c284310aa1001e00392bb198e122c02a811106b217149038b19178a2e7c5fb83e709b5015611c801f0b66001c2458cc7257604441ac85c50af606d402a81e1160a2ef45e883d9017e1c5a0f0c05119ba0d8202ac5b316622b8459d805516ad06d600392bb02220d642bd823909160c7c2ef89191b7101561ec8252807b3ff40da8469001e05f401e805482230444003d1f903c2001c0ff8aff23f2001c0ff898b041e0b845e1420f800e299a0ffd2bb0472007c1e9800723f20d642e281ff12e2288456f85b707d2225458b41ff8b8a07fc10785b705c21d545a5420f803e0f4c51683e914ca48c444a41ff8b8a45cc4bd83e909b62672003d2bb23f2001c0ff83590b8a1b9c3ef874f234e083a0ffca53000f001c2d991f906b217142bd86e70fbe1d3c0ff91a707ae3fdc00f805121ae2b8c577825387ce22520ffd1f906b21b9c3f487ab03fe007c1e98579146507fe8fc83590dce1fa43d581ff0dfe435c52341ffa3f20d6437387e90f56014450c863107ce435c51a4007a3f201444d086e70fbe1d3c00391f913421b9c3f487ab0fbe1d3c129801f234e07fa129d1f913421b9c3f487ab0fbe1d3c028895b234e259c12990d712fd094e1f38630841f01441ac898105ca2b920ffc9510b32254a0e8ca6f0a26256a0d8cadb0a0e2b2202cc059137906661d292b4825b036c76f410b841e14ac40840518332042c19a812d003e033c90d8f3900a106660858335025a00dc00f81b10af62b3c19a812d006e07440cc810b0b8a007c06781870d8e1ce46c9824b15720fa41ea8711091a0a4427f8669016a12d47328ac883630cd409681d10332042c01b85c5003e173c3f487ab0b322ae20ccc10b066a04b400f8a808217033c0ff9103066a033c0ff812d074a00dc2ab810b0332042c12980cf03fe05fc1d2812d04de0cd401b857b03a20fc42e281b107aa136c86a899c8217042c129c253066a04b401b857b019e07fc0bf83a5163209be36387392102428c8278e9705ea097429483c51d3a0b1c86180870e11094e19a80cf03fe05fc09681d107e20e9490582d5033a15044ba41ff866a04b40e883f1019e00dc2e2826f2462070491c81870d8e41f4130857f085a48942cc90d504a61e8471481fe84df0cd409681d107e2033c01b85c504de0fbc2bd82b90502299c0ff819d045e37d43d0859914a5) (ReplayFast.packedGroup 6 0x2ec7f487211f621d4c1f383890e7a2b6c17085130b8a04cc1ac807b040606ec55640098012030c2e380c1001a005c4b78973014e41d200bc009001a030c06085b707d60f5c8fe840504b61e8a004c00d12ea075c00680c10186047c1f585c707ae16dc10388af1d6220b420284ff02d2057c3d087a31dbe37d43a786970baa08c46ec831f00b602dc60d87030482000400b80090aba10dc8e2411f80a2260a061c007001a2592060c0070186030408f843902c20f5491c929c82c3014450c8489143d047e5078a0305a62852061c051018207fc0618a251432144c1e981c12539030e2e383d5106a43543d08df5018616cc5338a330962426426e40c38b8e0f5486a83eb253a225427f8a310d2e3b7a060c00d12b5029e3ee87df0fd237d43a787ab0baa37ac2438e708107001c4b240798e9a469c4cf4029833a1b22006c02917a2003403c8029014e020a006c029160a01e42e38029001a020c2db83dd0a323b7c060813d016a086c3a787df06ee1742060c09f084613643988884814f2c142e383c31779022e58190771775020e0148a5280f3001c55c802980f22c8c006808b023e020c03c8a6f07d6029c0148161018249ac2cc8beb02a21e82060cb43169e41cc48e838b165d00a61eb83eb0b8e082409280510afe2d5c9358599115e20b45bc890f0f421e8c28a81691bea08543e285d5046202dc01440a787ae082402880a70a320b7476f8b4f170216643d18215016a04f2053c05117120dc428c84a109ee13e4349823d0afe155c5c992730c7e0e7c372838280f3047c045800d014e030403c80c282a3432c8e340c3883e2c4a03cc0c30202054458e809f0a3a108c2498527232601e42288175042206120a8c19b160d040628688ae818715fc28c8edf047a2c2a060c00d0116047c05383eb0e1620d4457882d0f4214340ae8df5018217540ce837d17b103062db88350f461d3c6ec80b50f4237d41f5882d02ba22bc28684ff235203040cd8bde818305748d49087172a04f408440a787d6171c02880a714320f4c0b5840520ea1e8450f8519033637d476f86b714461a4c2bf9087143a286c1cf86e5049e136448086fc814f171c41a87a90f8241d453188350f4237d42ea819d014e471c53540a7906a1e846fa857f210e291c1fb85d5033a0e7c372838114b60f2c04f84230a3a0de4249844f0a89020e08f83eb0b8e022c006812500a20bc404180c1014e0f5c0808aef114e2c440a88b1b123a2bdc1c586ff0d9221543d081a501860c2a0a8c05115de15fc1b88b090e4e2bda080c10102c205441eb83eb0b8e0e2c3649073033a471c5f541618b6e171c0288b7904d22e042e8850108562dba080c0510afe04041b88151a1322ea2080cb7916de41dc3a68df50e4e421c5ad40c18106022c00680c103422fea060c57f17c6027c211851d1c5d029e5378083823e003429981d7093e05442db8083014e42647e98ef1163a1b346dd8af8814f171c0288ae90a0e41d490787dd0fbe1fa46fa874f0f56029c2ea408387ae16dc17883eb0b8e082409281d701821c2c41a88af105a1e843d1850d02d2057c6fa874f0ef617541188dd900b602dc00b8101047e08ec48888fd0e6e0b3c04f87290d36020c34b8c0082a3171c0288151143e28640b5907482a3171c41a87a90f8241d45314079813e108c28e91930926114403c411f801a001c08f8adb000e05440b08a810e162b220b0c051000e099c1e981931406283c5028507081e166c2ce85c5086e284c48e8a0882a3001c0ff8519150216dc76f813d016a37643a787a303d9047e0038adb093e07fc07d870b0237001c56440fb800e2a02045c00d01f6046c08f92390115047e00381ff023e29fc31191fd158d047e028800704ce0f4c08f8a7b14e2141c1f485aa823f001c0ff826f0e16054208dc0fb001a48e408f808b8116046c0b0411f800e014413381ff023e29fc56390770e9e1e8c3ef86ff20b22aac48e8ad2832716dc2da8a0e823f001c54081ff000e1c2c08f81518f521f0482c8591158a10ac38e411f8c620c3c3b540fb801a04940eb80510b7a127c08f82090b8e0fac0c981510b2a16dc518886b144a28fc15a843707aa18c45d487a10f4637d43ca877b0baa08c4192805b01f615541268337060a02741cd8c6082a3003408f81930b8e173c08d8150832714cc0c9820f02d6164428684ff1dbe098411ec09f084613643988498841f14cc0c985b70521064e2e381d71fd61a2c2e787df0fd21d3c3d588350236029a08fc49f001a001c08f83d303261fa40b787ab0af229c20c9c00703fe416416e8ad482df001c3f487ab03d905ae1e9833282a301441348a3e814f016c0288723113237ac6ec803102a205bc053861282cb001c55c400d801a001c0b2820f0432171c0b58a4b17862bfc1e18bb482d7001c0068165041e08642e3805102d6064c3a787df17a241d45de4219941629dc55b8ab1082e2a12107c00d000e2f1410785850af6086411e85c707520144129874f0fbe17445e5929706ed094e17391a7252e2d8a11ecaaf252e2ad210cca49252e2932107c3a915722f142e385cf0fbe1d3c0288a53234e2da20b2c00d000e127c10781651566292c5e18aff09822ed20b2c3a900a215ec52981930ea61d3c3df87df018a05947e98bc882cb171c83a8fd3062d031653b8ab71562)) (q (ReplayFast.packedGroup 6 0x2662da83d5072a2e22048c5d10fba37d4958807c80d701ac03ec09d23d501ae028800700c2002455081af037209cc7ea8acf00d61254560406b80ca018400381bb00d61aec2cd859d00fa2ab41f383231fa60eac548407d87162ab2035c0070fd21eac55683e7071641aa032c00900c201940038017159220d43d08df50baa067419d4065802e481c003806115922fa437183d5106a1e847588df50b0a17541958bd8809306047cc8ee70092032c3ae86af06f9018600b806500fa16d4035806500fa00240488051012616d41ea839500c22ea44138b8880cf019c4c140938e8e16d41ea8395134901f600b8bed00ca0024048801700a2024c03e83d50b8e2d1486a899a80fb018403e409380ca005c028909900fb2dec4138b9a80cb001c56a8017000e486c1ea85c5012601f40328965152214242074065800e002404885c5002e018490d84cb00c901f60038093018201440038009012217140498aa100c2088c1e084cb20ea2ea4089869700f9024604c83d5018616d41ca8bfb012216d41ea839517ed02462da80908187026400b8bed002e481c5f4809187aa024204cc017000e2b2456a8017000e1ba40288098818325941698ada813302642838ada81331714567857b07aa172c5508adb0fc61fa4339871f0f561a8c343890b02122ab2049c017023501ae1ea8bed072a2fea032c1b10ba101861cf8102802f002410580992082001c004801700ca02644c780610b82082c25088110a5a01ac0f2844b0a2e102c17b80d3012501ae92680c10b8e039c03540c1956e2acc1ba8aae813301840328017001217041ac85c50dce263c921806b02162ecc25081810be641f426c85170a9a1b0c715844f09e901ae9268d81178501863ee8df500ca001c04c806b1fa6018455c40998fba37d40328017000e0d642e2806b157249d48438b3b21322e3a035c065002e263a032c0c300a2337404c806507d6002400b80c10f4237d403540c180a20302061c06507d601443f487ab01833374202406580ca03ea04cc065002e25d2041d09916ad019604183d5002e002403288350f421ea46fa87c100d7171c1f5823101ea17540ce90d50b82082c0358181238e0d648438811182602645988463085e1b0c2a840998d2e3bc48a586f521be15a2035c5c721aa01ac1ac8fd3016e2d340ad81ab167d01ae84386e7173e42645a64065810601440048017130601941ac86e3106a01ac3d081510e5901ae1f585c707aa20d44d287a11bea4a7411884ff064e03d4378406780ba261a032c0990302170441a87a11bea209c2ea8987033a0e7c03386e507ee08041c1838100d6019204cc3d50e5a267c048c57b1d61020e0488083002e002410580070186030404c83588187170427f85130a1e2b3455f81810216030a060c091001217040038acf0302042c060857f1582145c061c4d920fa17cc8c7854d0d1a113c6f340c1800e005c2c88289213205ba04cd041159d024604180170012001c04883591fa60c7c05b8ac10a1e161404c40b784161704408852d0942079437184f120c9026600385911b62123c26540918b661714373857b0996078484c8a908107005c041408b87f61b9418640658a9a0efc11340178012003682383c11f9205c48f380df20c214647d682a101260242004c017001a002407a800700ca030408982190b8e02641f882310eb61d3c0458009000e003400b80650182044c10c85c701ea02641f885b70f32141c5de409996662b741e18b3880cb00345e88017001a002407a8099160a01944c74099800e00240068017013216f408580788133014455c8b0501ea019404c8113131d02662e38b69178a469c3a68b3b1bea43b203cc51901b5016e24b91a7166900862da81f8802f294c006c079001a005c2e3800901ea0fac1188df50f4239c41c4875b0e9e37ac0ae87dd0252008402889670dfe25a481c805b07e501e600b8021001a171c00480f507d608c46fa87a11ce20e243ad874f1bd60574102812900a216644c180790dfe02644c3897d00ce03b200bc007002e2a0202dc41906b1005e0038021001a005c4b24021801a002407a805b0b8e0fac1188df50f42008202dc0fb000e003402d800902262a449358ac880cf06b42ba405b801a002400380510226016c5398a7107d220b40b6851914fa16f408580da80b706d408985b7000e07b43d187a90e9e1f046ec91a7016a2b3c0cd85f315aa1064560400d801203d402881ff0b8e0fac1188df50f421c8c1e984048013001c028800d0012016c2db80b700ce29dc4b58afd15ca171c2848110818301440608a7712d62bf45728b030b8e202c39d40c18182171c06187751fe9030e4c483c3131903062db80c512be1f0c3ab8fe8816f016c2db8009000e0034028806714ee25ac5728b030b8e144c11285d115ba1f743ef8df50e9e469c57f84b121320d2a033c05b0012003403385c7131e0b845e840678012059202dca5300130024003800d01820f5c2db812900ce06fc6ec874f0f4615e4078805104ce1bfc05b805b14e229d42e2916906b102de2db8dd90e9e1e8c3a9877d02520f5c3908fb104de0ecc166834119661bbc7784067818200240068129000e014400b8a7f14e6144c02d85c506b212c494b8a7d00ce0a8a02dc12914fe144c1eb85b708ae103c1f38a71213229d200bc1290b6e) (ReplayFast.packedGroup 6 0x1863f487ab10ba0fa4519405b948207645504029801e02244f3800f019e02244ea80290b8e0f4c007810500ba02244ed90990112003c02d80cf13a9016e00780890052272c4f985c707a6022406280371401016600789e6806f141c2074029a3f20164007c0071f66003a00acbc30af62f22007c061005200dc00a809f00f2001c02d8091001e146407085b7167636d41f88c4301ea111a00ac00700b601e401b802900c202442e385b716762f145d9837707e202942c28b690eb2005407b817a80f3001c018805b806e00a42e380610b6e016c03c8495010a173c18b907501710216003805b00f200a401b80a7092a0212053c51b013e0e7c05340b997861b9c5e440a7863a029a03cc05b006e00a42e380610b6e10ac032808500f21742042c7dd1bea48b203cc1151779016e01b80290b8e01842db8213010a016c2ab8099017217443ef874f05ce2f140528b6880b700dc05c80610052171c01b808500f237d42db85d10fbe1d3c02d83f1045e05ec0428007012200dc01485c700c22f145d980a501ee2da203cc5b70fba01e418b85ce8173140c5dd85011761021601b802900c216dc05c8503010a24745c78415238d02160308029006e02e428185c70b6e17443ee8df5251e2f2c160839f0052018401b8b3b17962da45d983f10afe0f6c04e8084817300dc5e840798b6e1f742cf85d0806f036c0038091005201e40818037001e018404f810f07d602e42bd809910a22e0a007c00f04c502e604f83eb00c20f5c4168405092a05743d08bf31bea1754843819d052e2e7a01bc1030052018405c83eb07ae16dc0808eb1105a2f7493e816d006e2dc205cc103000e01e4070802900c20f5c2db800717c62fdc2c280b90091040e003803100f3018401480790216040c04f810f02222fa42bd849517d9044603080790206027c087850717ee12542bd8bfa821f0fac1eb85c70b6e219c1c48084821700a403c83eb00c20f5c081842b0216043c416840502ba1e846fa85d5033a0de41d28b7a821f2fb403283711735042e01480790206001c283810b0c022e22085c507085601845fd837100ca2ea2081c6630a8e2fc207dcbf702da2e2205cc15d17ee05b424e8b88814f09641588e2f04ae10fa03cc5c700c216dc05385d08063038428c85bd23fe032c769867700f2021c76f8693058e04fc1e683008053001c18e80db000e091c55c8007048e018401480b900c22a44567803107d2063c04c40b98b8a0264018ca91159e0d84550402980c2001c01880e11832091c2f9904100522a445608adb0a1a03ea018c007048e2ae40308007048e00c454881b1159e0fa407d85c5105a02640b68aa08063018400382470122075c0928a91159206c444783e901f61714416834701322b5401880b9154224748e3815f155a0674357838b116a02541358305074e31ca07dc3d70b6e103a00ec01d01f502162db804909660b52007c00f010903ee1d081730e0d039e0a3817101af024427740cd8a323032042c52f0f1901860668a5300c229ba032c39f0dca04243468693049e3ccc183406180ca0f4c00380e707d601842d892312472038420287a10a32066c8ff8df51da619dc26e80851d1e0912030c5c707a6035c0308a33081e141c531406181ae0fac2e383d3000e038407d850d080a3ac43d08df5045e08c40ce80f514b617cc307806081f7171c1e980f1881e28ca06bc007063203c427f85070226035c04f814b01c2298a078c5c7241e174407a87e90f561bfc4968a4681cf001c25e8a1680cb29bc03280f10b6a141c52080db006e039a078ca4100ca036c01b8099000e0f7c04880f701e216c491892391f46032c0c3889723fe1464358807908223c0c1648ede81e3039c28680f081ef23940db85bb02e61272078c3eb14c6296c52380e10be6069c03082d481cf0fac2e385d10fba37d411784ed09b9036e7d9800680cb001c0328a16819b001c32480dd07c6087c0b8809d0a0a001a045c39d0115032e2de810a806f155c01b40c585be27fa061c497164902ce0eb80b281830cd41614099866a00da019c159006502260eb8088812712ac07b4091819a0aea035c20d09050196087801e80c708b4102406194ce15ec53540498b8e13242e740298b8a2b52004c15303a9001e0148b05001201842da8029000e2ae44c785c70a1207e42e88b3b0fba37d41d38049171e421c15f40498b8e16d44c785090ba21f8c38f873d0fbe1dec0fc8b3b04ee0b445e840178b8a1e4a004c00900c200a400b85df00c601243a48d7d178a161424a8bb280c7002403180170bbe00a403087491b6a35f2031c1810ea101860148017177900a603080630052014466e801716260fac2e385930b6a41d42e8850912e500a603185c700c200a4032806b0122027c2b58b2315f20e1483a409180ca018c0308b0b0b6a171c280809080d701440308af08053014466e800900c6171c030806b0052024c58e4029813e060495c81fd071200a2049c05119ba018c2e3806100ca0ae402e806b013e16d41f58af9073e080c0ce832d05a901ae030806300ca2c2c0288cdd0b6a140494e406580c2005c5894063800e2a04030c06300c2024c032406380c2019400380c080c30194030800900a201ac04c85c707aa02741d3807d0d5a3a2c0ce81b90baa1b241398df50716018c3d085991661)))) (q (q (q (ReplayFast.packedGroup 6 0x4b40178032806f04444d74033942e259422b8ada805f17141e98005005e43541e7402f8b8a0f4c02e8005134a256c4c3810108da26542bd8065133d009601280590daa0562012c0590aae001400b8ef10dca10b44c78ab917a22e3c0bd82aa802f0014216898f025e2f42002c0050052037c018800523f2009401780050052170406f800f002e082c19a849f00a604f47ed812d217a3a6c42e80d302121e843718274805f005c0128391000a0f4c2e288b70b020ebc433812d061e04ca012c0050052037c018802f000a00a40078335004a27ec37180d2805f0014014800f002e0cd48fc802501a626f43728078804b001401485c101be003c1058335027a158a002c02507fa005c1058005005e02241c8803309a602242c0887f080e1e943d482830f820a340338be2806700cc1ac8089080e1ea43e0828d016e2f745f1858710fd00ce2c0887f06ca49a4209402f800a00bc0128033002e082c4e18a0105a627cc01b84d3000a0094019802f002e28044e182d313e617140388005004a00cc0178017140200dc4e182d313e6144c1e98579081e1e9c2ca85970e7a1c7c2f484a1086e029c4ed4037804a00cc00b802f13860b4c4f983d313ee00dc1ac806d00e346744e5406d8af21ea43e080b706ea27b201bc025006609fc4fb8017005e270c16989f30b82144c1e9820b0aae1714373857b0a46078438887dd13960ed41db83e70f36276c24d808b0b5e0cc41978530800b009401983fd002e082c4d2894d01120e4420387a50f520a0c3e0803700da0d643718f5f0022038c25184a51dc618dc002406d81121604829832700cf135c2c64037802e00944d28033129a0e4420387a90f8202244cf86e706ea0d6405b8994805f00dc012806d00ce00dc36a85c5004a00cc00b80771402144c1e980c5081e00bc44a406d80ee022201bc02500ce00cc00b86d50b8a37bc1e98089240e28044f98895006e00be1f389cb005e276a033c0250066024a012c017004a019c0368007041601c456d89bd12ca0e4443f85810b160d6456086e31ebe464c071872a80e3171c00b83d3041641041ac88b700ba25344ed90d52132272a036c00703c5019e00183590b8a37bc00b83d300ce2b6c0d8921b12ca103c44a8a91213204ca033c5c5002e0f4c19a83eb00ba019c86a806d112a484c0689099173501b60418ba880cf0fac2e289a500ce48dc84c802a804b01c4001800700da005c1e980b71fa604b420287a90f8203942e38adb004a21ec4b240e5825a10143d487c102361c442e7832701dd01c61ac801700e2001c92480e5137a25941c8887f15b5039600385c507a622dc1f5827f198901c61ac8def00e1036e1fb8c1680e3481c2e2801707a60cd403890990266021444a8adb00ba2ea2042c06712c901c690385c5025a00ac56d89a521aa2d5a015c895133600dc4be4017805600a400b80850dc6082c2938f5f0ae2128c25280e3000a01c431b922f2579021600b86e3005600a40078335010a034e2e080df0416014c09e8fdb257a3a6c9174085802e00ac01485c104c9005e01591f9005600a406f8017006314640188084802f00ac0078889249a005c01483350b9e1f746fa85c101be082c029813d1fb642f474d810902a5021e2758e368057021c03685c10056004401983fd04160cd419e80b7094220444ee81e50a5a0b1c4c78bd10b821a1c28985910aa61f8c334873d029644348e987d10866089c11983c11d75021e5e8802b01a60d64019898f0a26129c2f484a107fa279c2c085910fc61f8439e871f0506029c5c7838d0346498c26b858d176501de2f4919d0416304c06584a10b7e0ff4074828720de138431e81c9024619e433b873f00ee021c16384a881a700ac019888906b2263c10584a70b82128440885210b8a2f44253924d0b9e1f8414187e30e3e1cf43ef87c7178a279c0b3853d0836029c3048b8e814f170428990f70d0e1a8c33484e101ca034a019c64b000d00ae105802b00661b8c03685271ebe038c252807109c6131c71e403380662f42052c98d156e2ce43ba86848067005c01984a71bde029c77890990d9a029455c40a7802e0c7c4c785131a7a145c55c89e71676029c5d9403380560cd40038115131e04bc778821721321bbc0198eb48057054401580b71fa6000c18f800713ba34fa015c1510b8249341058359002e263c0af88890b9e1f746fa81550056426406d8ada82ab493400b88890b9e1f746fa881102b61914778909902aa055c37a8ead06b5057e2e0820b000e42f40b8864517a2056e926812e82b3001c4f34151a49a01b400b815100da0d6437385d1131614245da415180da1f746fa898f249a054484c8153a45a2ae20a8c02b025f2ae41128b3a81a702d40698235025d052e05a80e501a61204097413f929e21fc50a413d9fb61844408406d80da000c003413387d61102096c3eb07a1047e0cd8bca823716cc5a6872d21aa0eba08ad217249a21f4216411193ce253409489bc821f279c4a689c30eaa272a085c49f00510416003805113a9040e2508c130a2e113421040f7942e094486d86bd247248c46fa80b50be61f749218a5a81b71f746fa83ba81731a0c8d340a780fe3dda04fc5b7013d024e6f7899b01262532034c069039902964f38429171d027e5e28db51b55021609e80cb025901e64ed882713a9) (ReplayFast.packedGroup 6 0xe0018018814f000c2c740a5800626e204fc0031c3d02660018ba08127000c497408f80062fba045c00314d902260018b58810f000c5c6408580062e9a041c003169101e60018bf480ef000c5fc407380062a72038c00313c501be0018b7680db000c4e9406b80062df2033c00316c9019600189d880c3000c4ff405d8006293a02dc003147901660018b4080a7000c5174051877a3cfa024c00316a9011e0018bfc808b003c00191f9170e2fe45368ad9008a209c5d3404580061b941cf83eb0b922e1c1e98109080a1a3434987a10f4637d43a7822f234e06745fa80db049e1494231403d801e00a6001801f06b200a466e803d1fa62a340198ad9000610143d0878316aa435407c82b50b363aa44698687181e2e9a01bc00315b100ce0018b20805f023c022802f043a11cc6e8402f88fe4982014c01f06b21b8c00f83590052192408c8f9b0d5e1b740134029803e0d64371801f06b201cc014806f05c6168c2b88761037638cc22984f307c6087c0fa81f71bde008438483c5005e003a014c01f06b219241f180c70d5e15dc7f6876108121154014403180062f82017c0310c86195c37b802f0d6619a412f80568063000c37e82ad0d6a092c5c38349174d00be01584070f4e1c7c0018bfd17de142c353402b800646d2014c17d02e2035200fc02500062e1c001801f001e479400183d30b92426402e8ba6803f007c011802580060d3a011c003170d004e0018012803f000c5aa80030042007c007848b17de000c6638ba707163b540ce83e907a62ff428584010f421e9c3c5871f0f5a1b3485286870ade192c59040218006268a00fc00316aa003c1e9800313462b6400bc5c921a9003e0018bce800f06cc327400587a615e2001c003019e001402883fb1c263bc434b83a50dde439c0768e468007000c5c480050216000c00b800f000a007c003919d00b6041200fc017001e001436a85c5003e000c8639099140e25741d68a92803f000c00b800f130604a45204017800a042c105800f000a000c00b80070b82007c8ce8aa0803f000c0078007000a0fac0828fd31de220441ac86cd0a4216042624017800a000c00b8def1542032423d40178daa37bc2e2800500062dec83a87dd1bea426400ad08716b9001e0448007137e250416989d0801f000c5b440058006007c00a800f01822a840028003092e005400780c1002e07642e3802907d2008475984050f4237d411880f51482170406f85190d6e47a4029402183b2000c5208029001e170485e820b01c21464250813d1976121200bc00f13a90056001801f002a02cc5508003002a02cc24b80050b8e008c75990d513050056001801f000a005424b82ff000e1b5400b85c507d200cc0bf8411224e1a4436083c5058e1bbc38440158006125c002801f002a1b5401180250252436c0108df50fba1b9c0158def03a203da015c12914c606345f44025934a000c24b8005002a008c0158def22e61b541f4802522e6171c1f48251064e11b4416857b02ba42744cf402b80461b540018497000a269491b83e9099e00962e385d10fba37d4843822f09da261a011c0050006125c4c18129004229046f78b7a802f007c55040158b8e014400389bf097e2502002c003000a003c0608b68800b000c00280b316d10016001801f020a00540028ab8802b04544f34005802e00142ab8003092e263c112920b13ca2d9c2bf82490029005e001801f092e485c18980a4800b000c04c86d5000e2732001c003002e022424f8005000616dc01182cb002e47e40964023802e47e40018005126a005c044811f0006058c1ed85b715722f142c38048800b008c0018089002e127c0028003004a00ac00b8089005e066c535402fa462285c0308a670b8e161c2e7402b916e285a011d1f9002f000c00b8031005608e4002802b10360ff419a802306b21b54371801120060f9405784f306c615c2011c003011200ac1fe800503ae128440d8ed5041a005c2ab85c5005e16f403585e918260ec423190f70d8613ac043916f008e0b648f18022805f0f4c91880588057005c0018031000600bc00b800500560afa017c017000600bc018c5b7201100be0018017000a00ac36a831f1a7e005c001839103ae001460c802b06b20f4c04483352082065450b8cdb03b6171c364402b872222dc2c0813e802f005c11c8017041a001400181d701120cd42508025126a058c1ac86d51ebe0c7c8fa4025800a294a00bc003002e009449a82be804b00140018017085a282c52889570b8e144c2e887dd1bea20fc84c8a428007000c11c8024800700948fc802f0b6e000c015894d1402272c0878513006e1d92017c003000a26ba015c9e7000700940178031000e431c1e9800f0daa17141148005066a016400189a506e6178c1f4882d17e2015407d4003800a003c00386d50b8a0f4c863803100b2000c032805500560fa44be8b4510164452032c0650a2625f41b0899e80cb0f4c2078b4d24de02e202cc1d101e100c6002923100aa48e2017c025000a001c216800f0daa17140018a5317a2263c289809f0ba201543ef80bf17790096002802f001e00a41cb849f004a0f4c4d7812d080a20b43d1816d0e9e27dc21280b5006100de2e286d4805f00940028037000e1b541e98005066a17140179099010a04cc019805d0252291a017c5c5000a)) (q (ReplayFast.packedGroup 6 0xe840c383088103011c001831d00f23e1c019800f01161c2c047407f801e0124019926b011501ae1fa82371bfa06f409b84ac80cb4264024403188ee00c202fc47300610176238803080b311f401840538b0600c2026c46b006100fe2328030807b1184018403988be00c2017c45d006100ae22d8030804f0fd40134029824a00f200cc04d087610f42a18e56802311bc018400180321b8c0008ec70a4e038c0088029005616f4017854f0d861afc0658243039500be2338000805700bc014800f0042018401c808b011209c405e808e80530044007802f004200043718ec7033a006401484b1123a016c09984050f4237d401b822b01f2022c88e8fd300b10006008800f005e008400c86e31fa604b4000805b080a1e843d187a71bea1d3c39e805300560174023812d007e06741158036807f41940188511026201ec8f5402b80b610143d3873d0f4237d40238061006e03e4115861d033a41940184001801e3f4c096802f0042006401e8001007202dc0158060807300640178021007a003c0008035008e3f4c0308081024e0e4c018851f0a2201fc6a58d3d053e319a000c019005e008401e8047001e3f4c0008081024e0e4c018851f0046144469e806100fe0e44633829f1a95000637180010aae0d7c2ec88150f72303c023802f00423f4c05b8def00620c7c2888d3d09d6139c6608d3b00be18a42244035807e0192017cfd323f20064001802f006e003c0248023003a01841c880951a6e0e74042402f801e00cc0178049003233748fc812d056a47e400c80030dc600dc0308023041202541c88c07010a1e843d183f7181e0e743c18687187a0c8438a402f813a00bc2b58084805f02741d381d70032000c371835f005e0e2c011402f9b3a367c63980a71b3238cc15391851d4e00c423b8d9680330e8c01286e300721c241de8019078a0d5c37b86c706a6303c8fc8035005e00c47ac827d053202e201cc0190b4100d67dc80198032009424a8019004a47e437190e922ba1244163802f8dc617fc057906480333f4c0ae80bb005e009428c8019005e032405d80250a3200d4371806b032e3dfc2ef80c6806b00d43718e63005e02ec064803102ba147c1bd80190072177c04f8da71b7a11e463e8141015100e60ae80bb00320f84017851f006a03741a690ff04aa0d1200cc037001e0fac045801907ae436201ac6e31cc600bc0188039006a147c18e80ff028a027c04b40a98dc6398c05d806b02ee06240cb87f6812f358463684791b0900e61bd80358a320092017c6e3006a00bc349868d03521bf2017c6e3006a032460780bb22ba1bf436283511c0604ac01784fd228604ec38d9178806b02ec064803122ba1b8c37b80c50e12303c1e283bd078e0f2493680b1032e494409584fd238e3d647a0803922ba4944095861b008e155c14e8653006a0a6c36b80a9218614447a985df0042025c93340c5a2ba0312064d15d0dc6009406480cd018a1c247f283c5077a05cc92881070255033601287b122ba1b8c37e86c51c060b1c0958121005d0326012801d030e00c48ae86e30a320dec2ef80c70dfa1b141638709078e430c02b84530e3607d417640c7a2ba1b8c0628709078a0ef41e3925121861592062c657058d030e2af855b0ab23432060cd070abe15746d740bf80fe00c205cc20503a60182056c3d7104900be0178499006102ae0098021073223942ab91f9226e01d474f80ab19b634dc0f38d3e81570a3c0e9406d839e0294685406580ca0e2c03640898026008a02ec0f9006d016e02e806707ae016a02ec3d307b60172037c1a700ed01ae1f0820b06523cb43768c0f1d9a18e433281a9006a0d52021d1f9006d00fe1c783910111004603784c3002100ae018802300f200ac1e981670b1207ca008c06b0dc60e1c0e2914f007e15c42d180110a9a0882008c06b010604947e980bb007e00443718387104615c42d1804307c6020618f85df013e350a037c06b010600443468fd30dc600fc09280bb0aae116422585a720ca0e4c8f08ee30b460b1c32885f500860f8c2ef809f063e36f42218dac8087071c1fe820d01e6089c38780aa807f0ff4037803f009a0204225869f23c219541638042810300c4037804d007e02b4017808105d902b62b981911bf902062748dfc80df4aec05d806f20f60202037c06b031605e407585bf015a179a035c08b2576400c11c80bf0176083405c806f00da030c044806720820fa41c7883d00d502e605f808f07b608e495d820d2082018403c800f0092058c05c40bf81064aec05f900300c2021404583db0e761d3c3d1908f001d02fe01180bb8026020e8fc802080a7030c02991a7010502e62dc8e230af102ce0f48cf6815f073c8ba852f0725009e0e191b7004d02a60548c7718f502a6816847708d63682031c13500c502560cf86ff07fe1e842cd921481230f5c10380bb042a008a01ac25d0819007604a831d0166011418e809d012a0e9c05783df0122095483c9029113618fc05482b301b219ec00e8139006900760a68475003a035a048c09d074e02bc04884fb0a364ae40b98183089e0b5c3fd4095813a0e9c10183a701221abc04a80b90006060c10240b981220e9c0dc86af012a03640dd80af028e044c102804b05d20dbc7258c948167192404e80dd07c6039c10f40af813a033200cc699011d) (ReplayFast.packedGroup 5 0xda01ec013007602240248037008e101c285812500020d643d2828300a61e9c38f87a1056e021404984450d9a1b3c36890a50d0e1a8c352866f00b100ee0eb80430722001c039401b824a0052005c125002a3b54000800703ae002c855801b103500e6003808480630a9c157804b1f9500a603d803b03ba02ca00ac0150042004c014806100020d640078037116e008a00ac0210026016c002808b00020d640078133080a1e846fa8015006e0dc4042402f8bbe005a013c3eb062208ba012c1cf014a33cc67c803919e1001e012881b023a045c1ae86e502120e74231862d004e1a3427584f30d8610d41838006804b08e48fc8025198e0184007808d23f2009401191f9198e01840008359001e101c3d282830f421e0c87b86870dca0e7403c80490afa059c0f7819d077100ae06180c0802f005c6468c97005e322200bc0171ba601346e54017806200f46ed4011802236946d8805f18f5001e03380071abe00ac6b4400780ba00fc6ac4005801e022c1eb86e50002021c04a8021004a0d640328023000a005c3d080370f06206c852800701ea0bf204ad099010e00048fc804511ca0674048c12d01160f5c01b84b900ed021e84c800100c2021c0558076810f021c030800f011b0e440114087810e022c046881b001e47e480183591daa083401084070f4a0a0c3d1804701ea0bcc0ce804900c2023c1f48091107a014c019810300f10236007808700b604b420187a11bea00040388036810f022c012800123f2003c0308037015a01da038c04900c247dc03b405380a602fc0f84035806a010c0384081a3f201fe01b819f010901ae030802300f20214045838d07b61b2c04b40679aca356c01c8d7080b318840f54043806a021c1c68066802b0054039401f803e0d62008c04300b2004463a404398f200c46d1403b98c235340ef8cee80070c6c01d808f0086000c18e808100d601fa040c00f00920fa404a803b011e010c001803723fa166404587a101fa37d40544043808600ec001831d012a02041f88047013e003c046906b067e1e8405a8df5011e029c7df80a980c249dc04b408d800600ec04a800f008e0e240478085071e018404e80a71f7e383c0bf808d033204dc0a182f9095e07ea053c70b0115025618e8032807700ec040c31b009100ee007831d0066000c01d8f390116146404085b90b321e8c3a78dd9016a025201dc0030076003c030831d0066020404591650e9e1e8c18d85990091025e0008076812b02740a4810d020e05cc7dc408180f202048fc831b00060c747c3800f006e04b49128405033614643d080771bea49dc8429087212e01840ce808501ea))) (q (q (ReplayFast.packedGroup 4 0x1a200ac015001600dc0378084802b002c048800e8027002c0038021006e003c04280770b92069c7d980270065004637d80070042004c0088fab0c0e002c00380210002005433d85eb003a118c0308035039e02940148c568023001c01080030026177c32c92bf000e008400184d109aa0042009c0070042000c00982a6802b37bc0038021000a0004022801500c1004e32c80070042004c0018519029a043400380210006306400b804f0021005e0038021000634ec69f804d18bd004e0038013013e002c01080030172000401886590ca644dc728801724e601f403640138c1a194c00980070042000c177801d00c2001400ac00b000e008401a80810002467a009c0070042000c1f180dd029e051c02882eb09d60af402b86db0e11002e0418007801e004c0118125002a001c0428001024a002c030801f01160f5c1c591990f461d3c8d383e7223a0054047805500f1002e00582290035002e0078089001600e4092800106b2445c222400b824a00041ac80130076101c3d28283007e014c01e80890f461e240058015000e00e402180410091010e0eb808b00d6426c05140418646005400384e50c7a0f4c85e831f0cb2010483e8033056a20dc03c403f824a067476a8014807b04940008359007a068c01cc039006d00f6047803d000e) (ReplayFast.packedGroup 3 0x14000801300290046005803680130064008829505260024005800100c202940e7802918a900661af80110516001c01080031a2e0a541498d3718be1bdc0168d3f24ca351200bc0071f660082004c009073e0004008801b052a196431f8657000e0084001875100c630640a780070042007428c8019002d006e0008011000e0084001809d029a051c7ab86590c7e007428c8017813e00ba004c011002e09e4000800b000e008403e80090ea1005e0088293052a18d472580750405004600882a50de6005c0038021013a002c0008ec3039e001c0108003013600ac04c4017800e008404e800b07060fdc000837f065e)) (q (ReplayFast.packedGroup 2 0x8400180e11c420f2c12a80130012005492783a30002028415492831c66009200ac011000e008413d80048027005c008c00f00220004019800d03ae002c01b831100e1004684c800d03ae002c0198fd3014a004401385c900ed00360308013000e008400680070042007400385df013e00840018d428027) (q (ReplayFast.packedGroup 1 0xe1d180130022003400580070042095400180dd000a0004007807f0121000e004801107be001c010800306060ba2004c00d03ae00441ef800b000e) (ReplayFast.packedGroup 0 0x2000c006800b006e003c01188b700ed)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27983 : (runProg 6 (evenMask 217) (s27983,get4 s27983 0) p27983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 53] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h24 h62 h80 h84 h103 h108 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have good : Claims4 f s27983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z615 u108 108),(R (R (R Z5052 u62 62) u120 120) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6015,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2530 49)⟩,⟨⟨(R Z162 u20 20),(R Z4212 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z980,(R (R Z5220 u62 62) u126 126),Z980,Z980⟩,⟨Z1838,Z6839,Z1838,Z1838⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R Z323 u39 39),Z4568,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1173 u24 24),(R Z5458 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2041,(R Z7320 u24 24),Z2041,Z2041⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z498,(R Z4827 u96 96),Z498,Z498⟩,⟨Z1409,(R Z5639 u120 120),Z1409,Z1409⟩,⟨Z2249,(R (R (R Z7471 u16 16) u80 80) u108 108),Z2249,Z2249⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z719 u80 80),Z5095,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1736,(R (R Z6310 u16 16) u80 80),Z1736,Z1736⟩,(R u49 Z2577 49)⟩,⟨⟨(R u84 Z186 84),Z4334,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1033 84),(R (R Z5245 u62 62) u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u103 Z346 103),(R (R Z4668 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1254,(R (R (R Z5501 u62 62) u112 112) u126 126),Z1254,Z1254⟩,⟨Z2083,(R (R Z7406 u16 16) u80 80),Z2083,Z2083⟩,Z3337⟩,⟨⟨Z519,(R (R Z4892 u62 62) u126 126),Z519,Z519⟩,⟨(R u84 Z1453 84),(R Z5693 u112 112),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2312 45),(R Z7643 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4076,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5125 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z6515,Z1765,Z1765⟩,Z2626⟩,⟨⟨Z264,Z4398,Z264,Z264⟩,⟨(R u93 Z1083 93),(R (R Z5275 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1950,Z1950⟩,(R u124 Z2976 124)⟩,⟨⟨Z392,Z4738,Z392,Z392⟩,⟨Z1322,(R Z5554 u112 112),Z1322,Z1322⟩,⟨Z2170,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2170,Z2170⟩,Z3412⟩,⟨⟨Z554,Z4954,Z554,Z554⟩,⟨(R u93 Z1486 93),(R (R Z5733 u96 96) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),(R Z7705 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z926,(R Z5161 u120 120),Z926,Z926⟩,⟨Z1822,(R (R Z6782 u16 16) u80 80),Z1822,Z1822⟩,(R u113 Z2713 113)⟩,⟨⟨Z289,(R Z4472 u96 96),Z289,Z289⟩,⟨Z1136,(R (R Z5429 u62 62) u126 126),Z1136,Z1136⟩,⟨Z1975,(R (R Z7194 u16 16) u80 80),Z1975,Z1975⟩,(R u127 (R u124 Z3030 124) 127)⟩,⟨⟨Z466,Z4774,Z466,Z466⟩,⟨Z1368,(R Z5599 u96 96),Z1368,Z1368⟩,⟨Z2210,(R (R Z7448 u16 16) u80 80),Z2210,Z2210⟩,Z3467⟩,⟨⟨Z575,(R Z5006 u96 96),Z575,Z575⟩,⟨(R u93 Z1532 93),(R (R (R Z5781 u62 62) u112 112) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R Z7799 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z5061,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6110 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2550 113)⟩,⟨⟨(R Z166 u20 20),Z4232,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1018 84),Z5228,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1854,Z6843,Z1854,Z1854⟩,Z2791⟩,⟨⟨Z331,Z4595,Z331,Z331⟩,⟨Z1190,(R Z5469 u120 120),Z1190,Z1190⟩,⟨Z2045,(R (R Z7336 u24 24) u108 108),Z2045,Z2045⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z502,(R Z4850 u96 96),Z502,Z502⟩,⟨Z1413,(R (R (R Z5648 u62 62) u120 120) u126 126),Z1413,Z1413⟩,⟨Z2257,(R (R Z7480 u16 16) u80 80),Z2257,Z2257⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4027,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z724,Z5103,Z724,Z724⟩,⟨Z1752,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1752,Z1752⟩,(R u49 Z2589 49)⟩,⟨⟨(R u65 Z221 65),(R Z4354 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1037 84),(R Z5253 u112 112),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6937 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z357,(R (R Z4686 u62 62) u126 126),Z357,Z357⟩,⟨(R u93 Z1281 93),(R Z5521 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3353⟩,⟨⟨Z536,Z4911,Z536,Z536⟩,⟨(R u29 Z1468 29),(R (R (R Z5703 u62 62) u120 120) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R Z7650 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4086,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5138 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),(R Z6635 u108 108),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z2651 u20 20)⟩,⟨⟨Z270,(R (R Z4415 u62 62) u126 126),Z270,Z270⟩,⟨Z1113,(R (R Z5283 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1961,(R (R Z7074 u16 16) u80 80),Z1961,Z1961⟩,Z2992⟩,⟨⟨(R Z401 u80 80),Z4744,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1329,(R Z5567 u112 112),Z1329,Z1329⟩,⟨Z2182,(R (R Z7435 u16 16) u80 80),Z2182,Z2182⟩,Z3434⟩,⟨⟨Z558,Z4973,Z558,Z558⟩,⟨(R u93 Z1491 93),(R (R Z5739 u96 96) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z7735,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4170 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R Z5179 u120 120),Z936,Z936⟩,⟨Z1826,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1826,Z1826⟩,Z2734⟩,⟨⟨Z293,(R (R Z4507 u62 62) u126 126),Z293,Z293⟩,⟨Z1144,Z5434,Z1144,Z1144⟩,⟨(R u103 Z2010 103),(R (R Z7199 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u124 Z3034 124)⟩,⟨⟨Z476,Z4801,Z476,Z476⟩,⟨Z1380,(R (R (R Z5606 u62 62) u96 96) u126 126),Z1380,Z1380⟩,⟨Z2229,(R (R Z7455 u16 16) u80 80),Z2229,Z2229⟩,Z3493⟩,⟨⟨Z585,Z5014,Z585,Z585⟩,⟨(R u29 Z1555 29),(R (R Z5800 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2514 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5066,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6215,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u84 Z175 84),(R (R Z4246 u62 62) u126 126),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1022 84),(R (R Z5233 u62 62) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1865 u108 108),Z6857,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u103 Z335 103),(R Z4608 u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1198,(R Z5477 u120 120),Z1198,Z1198⟩,⟨Z2049,Z7383,Z2049,Z2049⟩,Z3320⟩,⟨⟨Z506,Z4859,Z506,Z506⟩,⟨Z1425,Z5663,Z1425,Z1425⟩,⟨(R u45 Z2297 45),(R Z7567 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4042 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z748 u16 16),(R Z5111 u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1756,(R (R Z6338 u16 16) u80 80),Z1756,Z1756⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z233 65),Z4370,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1041 84),(R Z5259 u96 96),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1936,(R (R Z6941 u16 16) u80 80),Z1936,Z1936⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z4702 u62 62) u112 112) u126 126),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,(R (R Z7418 u16 16) u80 80),Z2133,Z2133⟩,Z3375⟩,⟨⟨Z543,Z4925,Z543,Z543⟩,⟨(R u29 Z1473 29),(R (R Z5713 u96 96) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R (R Z7660 u24 24) u108 108),Z2329,Z2329⟩,Z3641⟩⟩,⟨⟨⟨Z88,(R Z4102 u112 112),Z88,Z88⟩,⟨(R Z906 u20 20),(R (R Z5144 u96 96) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1800,(R (R Z6733 u16 16) u80 80),Z1800,Z1800⟩,(R u124 Z2662 124)⟩,⟨⟨Z281,Z4429,Z281,Z281⟩,⟨(R Z1118 u24 24),(R Z5298 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1966,(R (R Z7078 u16 16) u80 80),Z1966,Z1966⟩,Z3019⟩,⟨⟨(R u1 Z408 1),Z4753,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,(R (R Z5575 u62 62) u126 126),Z1353,Z1353⟩,⟨(R Z2186 u108 108),(R (R Z7439 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3454⟩,⟨⟨Z562,Z4982,Z562,Z562⟩,⟨Z1500,(R (R (R (R Z5748 u62 62) u96 96) u120 120) u126 126),Z1500,Z1500⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7748 u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4183 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z958 u20 20),Z5208,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1830,(R (R Z6791 u16 16) u80 80),Z1830,Z1830⟩,Z2747⟩,⟨⟨Z297,(R (R Z4534 u96 96) u112 112),Z297,Z297⟩,⟨Z1148,(R (R Z5441 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u103 Z2019 103),(R (R Z7297 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u124 Z3080 124)⟩,⟨⟨Z486,Z4806,Z486,Z486⟩,⟨Z1384,(R (R Z5615 u62 62) u126 126),Z1384,Z1384⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7462 u16 16) u80 80),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3500⟩,⟨⟨(R Z590 u16 16),(R Z5025 u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z5812 u62 62) u120 120) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2519 113),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z694 u16 16),Z5089,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u84 Z181 84),Z4317,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1027 84),Z5240,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1870 u108 108),(R (R Z6886 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2841⟩,⟨⟨(R u103 Z342 103),Z4652,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1230,(R (R Z5492 u62 62) u126 126),Z1230,Z1230⟩,⟨(R u103 Z2060 103),(R (R Z7400 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3327⟩,⟨⟨Z510,(R Z4872 u120 120),Z510,Z510⟩,⟨(R u124 Z1443 124),(R Z5676 u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2303 45),(R Z7634 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z5118,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1760,Z6383,Z1760,Z1760⟩,(R u113 Z2614 113)⟩,⟨⟨Z256,(R Z4378 u96 96),Z256,Z256⟩,⟨(R u93 Z1070 93),(R (R (R Z5266 u62 62) u96 96) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,(R (R Z7038 u16 16) u80 80),Z1945,Z1945⟩,Z2966⟩,⟨⟨Z383,(R (R (R Z4715 u62 62) u120 120) u126 126),Z383,Z383⟩,⟨Z1315,(R (R Z5538 u96 96) u120 120),Z1315,Z1315⟩,⟨Z2151,(R (R (R Z7424 u16 16) u24 24) u80 80),Z2151,Z2151⟩,Z3392⟩,⟨⟨Z547,(R Z4932 u112 112),Z547,Z547⟩,⟨(R u29 Z1477 29),(R (R Z5720 u96 96) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),(R (R Z7668 u24 24) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4116 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z922 84),(R Z5153 u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1818,Z6774,Z1818,Z1818⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨Z285,(R (R Z4462 u62 62) u126 126),Z285,Z285⟩,⟨Z1124,(R (R (R Z5305 u62 62) u112 112) u126 126),Z1124,Z1124⟩,⟨Z1971,(R (R Z7189 u16 16) u80 80),Z1971,Z1971⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R u65 Z452 65),Z4761,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,(R Z5593 u112 112),Z1357,Z1357⟩,⟨Z2197,(R (R Z7444 u16 16) u80 80),Z2197,Z2197⟩,Z3460⟩,⟨⟨Z568,(R Z4997 u112 112),Z568,Z568⟩,⟨(R u29 Z1505 29),(R (R Z5759 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),(R Z7776 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4202,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z968 84),Z5212,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1834,(R Z6821 u24 24),Z1834,Z1834⟩,Z2779⟩,⟨⟨Z308,(R (R (R Z4547 u62 62) u96 96) u126 126),Z308,Z308⟩,⟨(R Z1169 u24 24),(R (R Z5452 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z7301 u16 16) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z492,(R Z4815 u96 96),Z492,Z492⟩,⟨Z1403,(R Z5621 u120 120),Z1403,Z1403⟩,⟨(R Z2241 u111 111),(R (R Z7466 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3527⟩,⟨⟨Z599,(R Z5042 u112 112),Z599,Z599⟩,⟨(R u93 Z1593 93),(R (R (R Z5855 u62 62) u112 112) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2524 49),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z5058,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6042 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2531 49)⟩,⟨⟨Z163,Z4214,Z163,Z163⟩,⟨Z988,Z5223,Z988,Z988⟩,⟨Z1845,Z6840,Z1845,Z1845⟩,(R Z2785 u126 126)⟩,⟨⟨Z328,(R (R Z4582 u62 62) u126 126),Z328,Z328⟩,⟨Z1179,(R (R Z5460 u96 96) u120 120),Z1179,Z1179⟩,⟨Z2042,Z7327,Z2042,Z2042⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z499,(R (R Z4836 u62 62) u126 126),Z499,Z499⟩,⟨Z1410,(R (R Z5641 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2251,(R (R (R Z7472 u16 16) u80 80) u108 108),Z2251,Z2251⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z720 u80 80),Z5096,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1749,(R (R Z6317 u16 16) u80 80),Z1749,Z1749⟩,(R u49 Z2578 49)⟩,⟨⟨(R u84 Z187 84),(R Z4350 u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1034 84),(R Z5247 u96 96),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 Z1905 109),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z347,(R Z4674 u112 112),Z347,Z347⟩,⟨(R u29 Z1255 29),(R (R (R Z5504 u62 62) u120 120) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3339⟩,⟨⟨Z522,(R (R (R Z4896 u62 62) u112 112) u126 126),Z522,Z522⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5696 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2314 109),(R Z7644 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4078 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5127 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1786 u39 39),Z6538,(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2628⟩,⟨⟨Z265,(R Z4402 u112 112),Z265,Z265⟩,⟨Z1091,Z5278,Z1091,Z1091⟩,⟨Z1951,(R (R Z7071 u16 16) u80 80),Z1951,Z1951⟩,(R u124 Z2986 124)⟩,⟨⟨Z395,(R Z4740 u96 96),Z395,Z395⟩,⟨Z1325,(R Z5555 u120 120),Z1325,Z1325⟩,⟨Z2171,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2171,Z2171⟩,Z3417⟩,⟨⟨Z555,(R (R Z4964 u62 62) u126 126),Z555,Z555⟩,⟨(R u93 Z1487 93),(R (R Z5734 u96 96) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2381 u112 112) u126 126),Z7707,(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z927,(R (R Z5163 u62 62) u126 126),Z927,Z927⟩,⟨Z1823,(R (R Z6783 u16 16) u80 80),Z1823,Z1823⟩,(R u113 Z2719 113)⟩,⟨⟨Z290,Z4492,Z290,Z290⟩,⟨Z1137,Z5431,Z1137,Z1137⟩,⟨Z1976,(R (R (R Z7195 u16 16) u80 80) u108 108),Z1976,Z1976⟩,(R u127 (R u124 Z3031 124) 127)⟩,⟨⟨Z471,Z4777,Z471,Z471⟩,⟨Z1369,(R Z5602 u96 96),Z1369,Z1369⟩,⟨Z2211,(R (R Z7451 u16 16) u80 80),Z2211,Z2211⟩,Z3488⟩,⟨⟨Z579,(R (R Z5007 u96 96) u112 112),Z579,Z579⟩,⟨(R u93 Z1534 93),(R (R (R Z5784 u62 62) u120 120) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R Z7801 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3850,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z5062 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6174 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z167 u20 20),(R Z4234 u112 112),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1019 84),Z5229,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1856,Z6848,Z1856,Z1856⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨Z332,Z4600,Z332,Z332⟩,⟨Z1195,(R (R Z5471 u62 62) u126 126),Z1195,Z1195⟩,⟨Z2046,(R Z7338 u24 24),Z2046,Z2046⟩,Z3317⟩,⟨⟨Z503,(R Z4852 u96 96),Z503,Z503⟩,⟨Z1414,(R Z5654 u96 96),Z1414,Z1414⟩,⟨Z2260,(R (R Z7481 u16 16) u80 80),Z2260,Z2260⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4028,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z745 u16 16),(R Z5104 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1753,(R (R (R Z6323 u16 16) u80 80) u108 108),Z1753,Z1753⟩,(R u49 Z2590 49)⟩,⟨⟨(R u65 Z226 65),(R (R Z4362 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1038 84),(R Z5254 u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1924,(R (R Z6938 u16 16) u80 80),Z1924,Z1924⟩,Z2916⟩,⟨⟨Z360,(R (R Z4687 u62 62) u126 126),Z360,Z360⟩,⟨(R u93 Z1286 93),Z5522,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3357⟩,⟨⟨Z539,Z4915,Z539,Z539⟩,⟨(R u29 Z1470 29),(R Z5708 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),(R (R Z7653 u24 24) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R Z5141 u96 96),Z883,Z883⟩,⟨(R u103 Z1796 103),Z6655,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z275,Z4422,Z275,Z275⟩,⟨Z1114,Z5292,Z1114,Z1114⟩,⟨Z1962,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1962,Z1962⟩,(R Z2997 u126 126)⟩,⟨⟨Z402,(R Z4747 u120 120),Z402,Z402⟩,⟨Z1330,(R Z5568 u120 120),Z1330,Z1330⟩,⟨(R Z2183 u108 108),(R (R Z7436 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3437⟩,⟨⟨Z559,(R (R Z4977 u62 62) u126 126),Z559,Z559⟩,⟨(R u93 Z1493 93),(R (R (R Z5741 u62 62) u96 96) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2456 u64 64),Z7736,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4173 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z953,(R (R Z5181 u62 62) u126 126),Z953,Z953⟩,⟨Z1827,(R (R Z6787 u16 16) u80 80),Z1827,Z1827⟩,Z2737⟩,⟨⟨Z294,(R (R Z4508 u62 62) u126 126),Z294,Z294⟩,⟨Z1145,Z5436,Z1145,Z1145⟩,⟨(R u103 Z2013 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 Z3035 124)⟩,⟨⟨Z477,(R Z4802 u96 96),Z477,Z477⟩,⟨Z1381,Z5608,Z1381,Z1381⟩,⟨Z2230,(R (R Z7456 u16 16) u80 80),Z2230,Z2230⟩,Z3495⟩,⟨⟨(R Z586 u16 16),(R Z5017 u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5803 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2515 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3855,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z671,Z5067,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6266 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2555 113)⟩,⟨⟨Z176,(R (R Z4247 u62 62) u126 126),Z176,Z176⟩,⟨(R u84 Z1024 84),Z5235,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1866 u108 108),Z6858,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨(R u103 Z336 103),(R (R Z4614 u62 62) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1199,(R (R Z5479 u62 62) u126 126),Z1199,Z1199⟩,⟨Z2050,Z7389,Z2050,Z2050⟩,Z3321⟩,⟨⟨Z507,(R Z4864 u120 120),Z507,Z507⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5668 u120 120),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2299 45),(R Z7570 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4043 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),(R (R Z5113 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1757,(R (R Z6341 u16 16) u80 80),Z1757,Z1757⟩,(R u113 Z2604 113)⟩,⟨⟨Z244,Z4372,Z244,Z244⟩,⟨Z1042,(R Z5261 u96 96),Z1042,Z1042⟩,⟨Z1937,(R (R Z6943 u16 16) u80 80),Z1937,Z1937⟩,(R Z2942 u125 125)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z4703 u62 62) u112 112) u126 126),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1304,(R Z5533 u96 96),Z1304,Z1304⟩,⟨Z2136,(R (R Z7419 u16 16) u80 80),Z2136,Z2136⟩,Z3382⟩,⟨⟨Z544,(R Z4926 u96 96),Z544,Z544⟩,⟨(R u29 Z1474 29),(R (R (R Z5715 u62 62) u96 96) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),(R Z7662 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4108 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z907 u20 20),(R (R (R Z5146 u62 62) u96 96) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1808 103),(R (R Z6749 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨Z282,Z4434,Z282,Z282⟩,⟨(R Z1119 u24 24),(R Z5299 u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1967,(R (R Z7080 u16 16) u80 80),Z1967,Z1967⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨(R u65 Z434 65),Z4754,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,(R (R Z5577 u112 112) u120 120),Z1354,Z1354⟩,⟨Z2187,(R (R Z7440 u16 16) u80 80),Z2187,Z2187⟩,Z3455⟩,⟨⟨Z563,(R Z4986 u112 112),Z563,Z563⟩,⟨(R u29 Z1501 29),Z5754,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7749 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4184 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z959 u20 20),Z5209,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1831,(R Z6818 u24 24),Z1831,Z1831⟩,Z2750⟩,⟨⟨Z299,(R (R Z4538 u96 96) u120 120),Z299,Z299⟩,⟨Z1160,(R Z5443 u96 96),Z1160,Z1160⟩,⟨(R u103 Z2022 103),(R (R Z7298 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z488,(R Z4809 u120 120),Z488,Z488⟩,⟨Z1385,Z5618,Z1385,Z1385⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7463 u16 16) u80 80),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3501⟩,⟨⟨(R Z591 u16 16),(R (R Z5027 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2521 113),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z695 u16 16),Z5090,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1712,(R (R (R Z6303 u16 16) u24 24) u80 80),Z1712,Z1712⟩,Z2574⟩,⟨⟨Z182,Z4318,Z182,Z182⟩,⟨(R u84 Z1028 84),Z5241,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1871,(R (R Z6902 u16 16) u80 80),Z1871,Z1871⟩,Z2843⟩,⟨⟨Z343,(R Z4660 u120 120),Z343,Z343⟩,⟨(R u84 Z1233 84),(R Z5495 u120 120),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u103 Z2063 103),(R (R Z7402 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3328⟩,⟨⟨Z511,(R (R Z4874 u62 62) u126 126),Z511,Z511⟩,⟨(R u84 Z1447 84),(R (R Z5678 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2304 45),(R Z7635 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4070,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5120,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z6431,Z1761,Z1761⟩,(R u113 Z2615 113)⟩,⟨⟨Z261,(R Z4380 u96 96),Z261,Z261⟩,⟨(R u93 Z1076 93),Z5268,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,(R (R Z7053 u16 16) u80 80),Z1946,Z1946⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z385,(R (R (R Z4716 u62 62) u120 120) u126 126),Z385,Z385⟩,⟨Z1316,(R (R (R Z5540 u62 62) u96 96) u126 126),Z1316,Z1316⟩,⟨Z2152,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2152,Z2152⟩,Z3393⟩,⟨⟨Z548,(R Z4933 u120 120),Z548,Z548⟩,⟨(R u29 Z1483 29),(R (R Z5721 u96 96) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),(R (R Z7671 u24 24) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4122,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z923 84),(R (R Z5155 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1819,(R (R Z6779 u16 16) u80 80),Z1819,Z1819⟩,(R u49 Z2682 49)⟩,⟨⟨Z286,(R (R Z4463 u62 62) u126 126),Z286,Z286⟩,⟨Z1133,(R (R (R Z5308 u62 62) u120 120) u126 126),Z1133,Z1133⟩,⟨Z1972,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1972,Z1972⟩,(R u127 (R u124 Z3026 124) 127)⟩,⟨⟨Z455,(R (R Z4766 u62 62) u126 126),Z455,Z455⟩,⟨Z1358,(R Z5594 u120 120),Z1358,Z1358⟩,⟨Z2198,(R (R Z7445 u16 16) u80 80),Z2198,Z2198⟩,Z3462⟩,⟨⟨Z569,(R (R Z5000 u62 62) u126 126),Z569,Z569⟩,⟨(R u29 Z1506 29),(R Z5770 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),(R Z7777 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4204,Z141,Z141⟩,⟨(R u84 Z970 84),Z5213,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1835,(R (R Z6822 u24 24) u108 108),Z1835,Z1835⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z314,(R (R (R Z4548 u62 62) u96 96) u126 126),Z314,Z314⟩,⟨(R Z1170 u24 24),(R Z5454 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z7303 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z495,Z4819,Z495,Z495⟩,⟨Z1406,(R (R Z5623 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2243,(R (R (R Z7468 u16 16) u80 80) u108 108),Z2243,Z2243⟩,Z3528⟩,⟨⟨(R Z612 u80 80),(R (R Z5045 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z5858 u62 62) u120 120) u126 126),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2525 49),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z5059,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6062,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2532 49)⟩,⟨⟨(R Z164 u20 20),Z4220,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1016 84),(R Z5224 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1847,(R Z6841 u108 108),Z1847,Z1847⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z329,(R (R Z4583 u62 62) u126 126),Z329,Z329⟩,⟨Z1180,(R (R (R Z5462 u62 62) u96 96) u126 126),Z1180,Z1180⟩,⟨Z2043,(R Z7332 u24 24),Z2043,Z2043⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z500,(R Z4838 u96 96),Z500,Z500⟩,⟨Z1411,(R (R Z5643 u112 112) u120 120),Z1411,Z1411⟩,⟨Z2253,(R (R Z7474 u16 16) u80 80),Z2253,Z2253⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z721 u80 80),(R Z5098 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1750,(R (R Z6318 u16 16) u80 80),Z1750,Z1750⟩,(R u49 Z2579 49)⟩,⟨⟨Z189,(R Z4352 u112 112),Z189,Z189⟩,⟨(R u84 Z1035 84),Z5249,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 Z1906 109),(R (R Z6935 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z353,(R Z4679 u120 120),Z353,Z353⟩,⟨(R u29 Z1260 29),(R Z5516 u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2089 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3351⟩,⟨⟨Z524,(R (R (R Z4899 u62 62) u120 120) u126 126),Z524,Z524⟩,⟨(R u124 Z1455 124),(R (R Z5698 u112 112) u120 120),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),(R (R Z7645 u24 24) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4080 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5133 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),Z6551,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2649 u60 60)⟩,⟨⟨Z267,(R (R Z4413 u62 62) u126 126),Z267,Z267⟩,⟨Z1095,Z5279,Z1095,Z1095⟩,⟨Z1956,(R (R Z7072 u16 16) u80 80),Z1956,Z1956⟩,(R u124 Z2987 124)⟩,⟨⟨Z398,Z4741,Z398,Z398⟩,⟨Z1327,(R (R Z5557 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2179,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2179,Z2179⟩,Z3427⟩,⟨⟨Z556,Z4969,Z556,Z556⟩,⟨(R u93 Z1489 93),(R (R (R Z5736 u62 62) u96 96) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z7718,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4146 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z929,(R Z5174 u120 120),Z929,Z929⟩,⟨Z1824,(R (R Z6784 u16 16) u80 80),Z1824,Z1824⟩,(R u113 Z2720 113)⟩,⟨⟨Z291,(R Z4494 u112 112),Z291,Z291⟩,⟨Z1142,(R Z5432 u96 96),Z1142,Z1142⟩,⟨(R u103 Z2004 103),(R (R Z7196 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u127 (R u124 Z3032 124) 127)⟩,⟨⟨Z472,(R (R Z4782 u62 62) u126 126),Z472,Z472⟩,⟨Z1370,(R (R Z5603 u96 96) u112 112),Z1370,Z1370⟩,⟨Z2212,(R (R Z7453 u16 16) u80 80),Z2212,Z2212⟩,Z3489⟩,⟨⟨Z580,(R (R Z5008 u96 96) u120 120),Z580,Z580⟩,⟨(R (R Z1552 u96 96) u126 126),Z5796,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u113 Z2511 113),Z7803,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3852,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5063,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6185 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2552 113)⟩,⟨⟨Z172,(R Z4240 u120 120),Z172,Z172⟩,⟨(R u84 Z1020 84),(R Z5230 u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1857,Z6851,Z1857,Z1857⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨(R u103 Z333 103),(R Z4602 u112 112),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1196,Z5474,Z1196,Z1196⟩,⟨Z2047,(R Z7341 u24 24),Z2047,Z2047⟩,Z3318⟩,⟨⟨Z504,(R (R Z4855 u96 96) u120 120),Z504,Z504⟩,⟨Z1416,(R (R Z5658 u96 96) u112 112),Z1416,Z1416⟩,⟨(R Z2266 u60 60),(R (R Z7484 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4030 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z746 u16 16),Z5108,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1754,(R (R Z6326 u16 16) u80 80),Z1754,Z1754⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z227 65),(R (R Z4363 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1039 84),(R (R Z5256 u62 62) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1931,(R (R (R Z6939 u16 16) u80 80) u108 108),Z1931,Z1931⟩,(R u113 Z2927 113)⟩,⟨⟨Z366,(R (R Z4688 u62 62) u126 126),Z366,Z366⟩,⟨(R u93 Z1287 93),(R Z5527 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3359⟩,⟨⟨Z541,(R Z4916 u112 112),Z541,Z541⟩,⟨(R u29 Z1471 29),(R Z5710 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),(R Z7655 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4096,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z900,(R Z5142 u96 96),Z900,Z900⟩,⟨(R u103 Z1797 103),Z6679,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R (R Z2653 u20 20) u60 60)⟩,⟨⟨Z276,(R Z4426 u96 96),Z276,Z276⟩,⟨(R Z1116 u24 24),(R Z5294 u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1963,(R (R Z7076 u16 16) u80 80),Z1963,Z1963⟩,Z2999⟩,⟨⟨(R Z404 u80 80),(R (R Z4749 u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1341,(R (R Z5570 u62 62) u126 126),Z1341,Z1341⟩,⟨(R Z2184 u108 108),(R (R (R Z7437 u16 16) u80 80) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3451⟩,⟨⟨Z560,(R Z4980 u96 96),Z560,Z560⟩,⟨(R u93 Z1494 93),(R (R (R Z5743 u96 96) u112 112) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2457 u16 16),(R Z7741 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4174 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z954,(R (R (R Z5185 u62 62) u112 112) u126 126),Z954,Z954⟩,⟨Z1828,(R (R Z6788 u16 16) u80 80),Z1828,Z1828⟩,Z2744⟩,⟨⟨Z295,(R Z4518 u96 96),Z295,Z295⟩,⟨Z1146,Z5437,Z1146,Z1146⟩,⟨(R u103 Z2015 103),(R Z7230 u24 24),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u127 Z3044 127)⟩,⟨⟨Z478,Z4803,Z478,Z478⟩,⟨Z1382,Z5610,Z1382,Z1382⟩,⟨Z2231,(R (R Z7459 u16 16) u80 80),Z2231,Z2231⟩,Z3496⟩,⟨⟨(R Z587 u16 16),(R (R Z5019 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5805 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2516 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3856,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z692 u16 16),(R Z5069 u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6294 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2556 113)⟩,⟨⟨Z178,(R (R Z4248 u62 62) u126 126),Z178,Z178⟩,⟨(R u84 Z1025 84),Z5237,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1868 u108 108),(R Z6863 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u127 Z2831 127)⟩,⟨⟨Z340,(R (R Z4615 u62 62) u126 126),Z340,Z340⟩,⟨Z1200,(R Z5489 u112 112),Z1200,Z1200⟩,⟨(R Z2053 u39 39),(R (R Z7398 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z3323⟩,⟨⟨Z508,(R (R Z4866 u62 62) u126 126),Z508,Z508⟩,⟨(R u84 Z1441 84),(R (R Z5670 u62 62) u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2300 45),(R Z7576 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4044 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z5115,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1758,(R (R Z6342 u16 16) u80 80),Z1758,Z1758⟩,(R u113 Z2605 113)⟩,⟨⟨Z247,Z4374,Z247,Z247⟩,⟨(R u29 Z1044 29),(R Z5262 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,(R (R Z6944 u16 16) u80 80),Z1940,Z1940⟩,Z2946⟩,⟨⟨Z380,(R (R (R Z4704 u62 62) u112 112) u126 126),Z380,Z380⟩,⟨Z1307,(R Z5535 u96 96),Z1307,Z1307⟩,⟨Z2140,(R (R Z7421 u16 16) u80 80),Z2140,Z2140⟩,Z3384⟩,⟨⟨Z545,Z4927,Z545,Z545⟩,⟨(R u29 Z1475 29),(R Z5718 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),(R Z7664 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4114 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z920 84),Z5148,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u103 Z1809 103),(R (R Z6764 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u124 Z2668 124)⟩,⟨⟨Z283,Z4445,Z283,Z283⟩,⟨(R Z1121 u24 24),(R (R Z5301 u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1968,(R (R Z7173 u16 16) u80 80),Z1968,Z1968⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨(R u65 Z441 65),Z4755,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R (R (R Z5579 u62 62) u112 112) u126 126),Z1355,Z1355⟩,⟨(R Z2188 u108 108),(R (R Z7441 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3456⟩,⟨⟨Z564,(R (R Z4989 u62 62) u126 126),Z564,Z564⟩,⟨(R u29 Z1502 29),Z5755,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7752 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4194,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z960 u20 20),Z5210,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1832,(R Z6819 u24 24),Z1832,Z1832⟩,Z2753⟩,⟨⟨Z300,(R (R (R Z4545 u62 62) u96 96) u126 126),Z300,Z300⟩,⟨Z1165,Z5448,Z1165,Z1165⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z7299 u16 16) u80 80),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z489,(R (R Z4811 u62 62) u126 126),Z489,Z489⟩,⟨Z1394,Z5619,Z1394,Z1394⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7464 u16 16) u80 80),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3505⟩,⟨⟨Z593,(R Z5038 u120 120),Z593,Z593⟩,⟨(R u93 Z1591 93),(R (R (R Z5845 u62 62) u112 112) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2522,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z714,Z5092,Z714,Z714⟩,⟨Z1723,(R (R Z6305 u16 16) u80 80),Z1723,Z1723⟩,Z2575⟩,⟨⟨(R u84 Z184 84),Z4322,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1031 84),(R Z5242 u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1879 45),(R (R Z6917 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2846⟩,⟨⟨(R u103 Z344 103),(R (R Z4666 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u84 Z1239 84),(R (R Z5497 u62 62) u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2069,(R (R Z7403 u16 16) u80 80),Z2069,Z2069⟩,Z3333⟩,⟨⟨Z512,(R Z4885 u120 120),Z512,Z512⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5689 u120 120),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2305 45),(R (R Z7636 u24 24) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4072,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5122 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,(R Z6451 u24 24),Z1762,Z1762⟩,(R u113 Z2616 113)⟩,⟨⟨Z262,Z4382,Z262,Z262⟩,⟨(R u93 Z1077 93),Z5270,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1947,(R (R Z7068 u16 16) u80 80),Z1947,Z1947⟩,(R Z2971 u62 62)⟩,⟨⟨Z389,Z4733,Z389,Z389⟩,⟨Z1318,Z5544,Z1318,Z1318⟩,⟨Z2158,(R (R (R Z7426 u16 16) u24 24) u80 80),Z2158,Z2158⟩,Z3395⟩,⟨⟨Z550,(R (R Z4935 u62 62) u126 126),Z550,Z550⟩,⟨(R u93 Z1484 93),(R (R (R Z5723 u62 62) u96 96) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),(R Z7673 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4124,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z924 84),Z5158,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1820,(R (R Z6780 u16 16) u80 80),Z1820,Z1820⟩,Z2705⟩,⟨⟨Z287,(R (R Z4464 u62 62) u126 126),Z287,Z287⟩,⟨Z1134,(R Z5420 u96 96),Z1134,Z1134⟩,⟨Z1973,(R (R Z7191 u16 16) u80 80),Z1973,Z1973⟩,(R u124 Z3028 124)⟩,⟨⟨Z459,Z4771,Z459,Z459⟩,⟨Z1359,(R (R Z5596 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2199,(R (R (R Z7446 u16 16) u80 80) u108 108),Z2199,Z2199⟩,Z3463⟩,⟨⟨Z573,(R Z5002 u96 96),Z573,Z573⟩,⟨(R u29 Z1508 29),(R (R Z5772 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),(R Z7797 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3758⟩⟩,⟨⟨⟨Z148,Z4206,Z148,Z148⟩,⟨(R u84 Z971 84),Z5215,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1836,(R Z6824 u24 24),Z1836,Z1836⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z317,Z4553,Z317,Z317⟩,⟨(R Z1171 u24 24),(R Z5455 u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7305 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z496,(R (R Z4824 u62 62) u126 126),Z496,Z496⟩,⟨Z1407,(R Z5633 u112 112),Z1407,Z1407⟩,⟨Z2246,(R (R (R Z7469 u16 16) u80 80) u108 108),Z2246,Z2246⟩,Z3531⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5047 u112 112) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R (R (R Z5864 u62 62) u112 112) u120 120) u126 126),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2526 49),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3843,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z5060,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6070,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2549 113)⟩,⟨⟨(R Z165 u20 20),Z4230,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),Z5226,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1848,Z6842,Z1848,Z1848⟩,Z2787⟩,⟨⟨(R u103 Z330 103),(R (R Z4584 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1181,Z5467,Z1181,Z1181⟩,⟨Z2044,(R Z7334 u24 24),Z2044,Z2044⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z501,(R (R Z4847 u62 62) u126 126),Z501,Z501⟩,⟨Z1412,(R (R (R Z5645 u62 62) u112 112) u126 126),Z1412,Z1412⟩,⟨Z2255,(R (R Z7477 u16 16) u80 80),Z2255,Z2255⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4024,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z722,(R (R Z5100 u62 62) u126 126),Z722,Z722⟩,⟨Z1751,(R (R Z6319 u16 16) u80 80),Z1751,Z1751⟩,(R u49 Z2588 49)⟩,⟨⟨(R u1 Z195 1),(R Z4353 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1036 84),Z5251,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6936 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z354,(R Z4680 u120 120),Z354,Z354⟩,⟨(R u29 Z1261 29),(R (R Z5519 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3352⟩,⟨⟨Z531,Z4904,Z531,Z531⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R (R Z5700 u62 62) u112 112) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2317 109),(R Z7647 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5136 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z6563,Z1789,Z1789⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨Z268,(R (R Z4414 u62 62) u126 126),Z268,Z268⟩,⟨Z1102,(R Z5281 u120 120),Z1102,Z1102⟩,⟨Z1957,(R (R Z7073 u16 16) u80 80),Z1957,Z1957⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z400 u80 80),Z4742,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1328,Z5566,Z1328,Z1328⟩,⟨Z2180,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2180,Z2180⟩,Z3430⟩,⟨⟨Z557,Z4972,Z557,Z557⟩,⟨(R u93 Z1490 93),(R (R Z5738 u96 96) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R Z7734 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4154,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,(R (R Z5176 u62 62) u126 126),Z934,Z934⟩,⟨Z1825,(R (R Z6785 u16 16) u80 80),Z1825,Z1825⟩,(R Z2731 u125 125)⟩,⟨⟨Z292,(R (R Z4506 u62 62) u126 126),Z292,Z292⟩,⟨Z1143,Z5433,Z1143,Z1143⟩,⟨(R u103 Z2009 103),(R (R Z7198 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u124 Z3033 124)⟩,⟨⟨Z475,Z4800,Z475,Z475⟩,⟨Z1374,(R (R Z5604 u96 96) u120 120),Z1374,Z1374⟩,⟨Z2214,(R (R (R Z7454 u16 16) u80 80) u108 108),Z2214,Z2214⟩,Z3491⟩,⟨⟨Z581,(R (R (R Z5010 u62 62) u96 96) u126 126),Z581,Z581⟩,⟨(R u29 Z1554 29),(R Z5798 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2512 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3853,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5064,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6187 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u84 Z173 84),(R (R Z4245 u62 62) u126 126),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1021 84),(R Z5231 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1863,(R Z6856 u108 108),Z1863,Z1863⟩,(R u127 Z2828 127)⟩,⟨⟨Z334,(R Z4605 u120 120),Z334,Z334⟩,⟨Z1197,Z5475,Z1197,Z1197⟩,⟨Z2048,Z7372,Z2048,Z2048⟩,Z3319⟩,⟨⟨Z505,(R (R (R Z4857 u62 62) u96 96) u126 126),Z505,Z505⟩,⟨Z1419,(R (R (R Z5661 u62 62) u96 96) u126 126),Z1419,Z1419⟩,⟨(R Z2267 u60 60),(R (R Z7486 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4036 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z747 u16 16),(R Z5110 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,(R (R Z6330 u16 16) u80 80),Z1755,Z1755⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4364 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1040 84),(R Z5258 u96 96),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1934,(R (R Z6940 u16 16) u80 80),Z1934,Z1934⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z4701 u62 62) u112 112) u126 126),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),(R Z5528 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3373⟩,⟨⟨Z542,(R (R Z4919 u62 62) u126 126),Z542,Z542⟩,⟨(R u29 Z1472 29),(R (R Z5712 u96 96) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7658 u24 24),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z904 u20 20),(R (R Z5143 u96 96) u112 112),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z1798 103),(R (R Z6716 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R (R Z2654 u20 20) u60 60)⟩,⟨⟨Z277,(R Z4428 u96 96),Z277,Z277⟩,⟨(R Z1117 u24 24),(R (R Z5296 u62 62) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1965,(R (R Z7077 u16 16) u80 80),Z1965,Z1965⟩,Z3015⟩,⟨⟨(R Z405 u80 80),Z4751,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1347,(R Z5573 u120 120),Z1347,Z1347⟩,⟨(R Z2185 u108 108),(R (R Z7438 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3452⟩,⟨⟨Z561,Z4981,Z561,Z561⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R (R Z5745 u62 62) u96 96) u112 112) u126 126),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7742,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4182 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z957 u20 20),(R (R (R Z5188 u62 62) u120 120) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1829,(R (R Z6790 u16 16) u80 80),Z1829,Z1829⟩,Z2746⟩,⟨⟨Z296,(R Z4531 u96 96),Z296,Z296⟩,⟨Z1147,(R Z5439 u120 120),Z1147,Z1147⟩,⟨(R u103 Z2016 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z483,Z4804,Z483,Z483⟩,⟨Z1383,(R Z5613 u120 120),Z1383,Z1383⟩,⟨Z2235,(R (R (R Z7461 u16 16) u80 80) u108 108),Z2235,Z2235⟩,Z3498⟩,⟨⟨(R Z588 u16 16),Z5023,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1565 29),(R (R (R Z5809 u62 62) u112 112) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2517 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3857,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z693 u16 16),(R (R Z5071 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u84 Z179 84),Z4314,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1026 84),Z5238,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1869 u108 108),(R Z6864 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨(R u103 Z341 103),(R (R Z4616 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u84 Z1228 84),(R Z5490 u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2057 103),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3324⟩,⟨⟨Z509,Z4869,Z509,Z509⟩,⟨Z1442,Z5673,Z1442,Z1442⟩,⟨(R u45 Z2301 45),(R Z7633 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4054,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z5117,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1759,(R (R Z6343 u16 16) u80 80),Z1759,Z1759⟩,(R u113 Z2613 113)⟩,⟨⟨Z255,Z4376,Z255,Z255⟩,⟨(R u29 Z1057 29),(R (R Z5264 u96 96) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1943,Z6987,Z1943,Z1943⟩,Z2956⟩,⟨⟨Z382,(R (R (R Z4714 u62 62) u120 120) u126 126),Z382,Z382⟩,⟨Z1309,(R (R Z5537 u96 96) u112 112),Z1309,Z1309⟩,⟨Z2150,(R (R (R Z7423 u16 16) u24 24) u80 80),Z2150,Z2150⟩,Z3385⟩,⟨⟨Z546,Z4930,Z546,Z546⟩,⟨(R u29 Z1476 29),(R Z5719 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),(R Z7665 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4115 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z921 84),Z5150,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1815,Z6768,Z1815,Z1815⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨Z284,(R Z4450 u112 112),Z284,Z284⟩,⟨Z1122,(R (R Z5303 u112 112) u120 120),Z1122,Z1122⟩,⟨Z1969,(R (R Z7188 u16 16) u80 80),Z1969,Z1969⟩,(R Z3023 u60 60)⟩,⟨⟨(R u65 Z447 65),(R Z4757 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R (R (R Z5582 u62 62) u120 120) u126 126),Z1356,Z1356⟩,⟨Z2189,(R (R Z7442 u16 16) u80 80),Z2189,Z2189⟩,Z3458⟩,⟨⟨Z565,(R Z4991 u96 96),Z565,Z565⟩,⟨(R u29 Z1503 29),(R Z5757 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),(R Z7769 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4198,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z967 84),(R Z5211 u96 96),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1833,(R Z6820 u24 24),Z1833,Z1833⟩,Z2770⟩,⟨⟨Z306,(R (R (R Z4546 u62 62) u96 96) u126 126),Z306,Z306⟩,⟨Z1167,(R Z5450 u120 120),Z1167,Z1167⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z491,Z4814,Z491,Z491⟩,⟨Z1400,(R Z5620 u112 112),Z1400,Z1400⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7465 u16 16) u80 80),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3506⟩,⟨⟨Z594,(R (R Z5040 u62 62) u126 126),Z594,Z594⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z5848 u62 62) u120 120) u126 126),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2523 49),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z718 u80 80),Z5093,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1735,(R (R Z6307 u16 16) u80 80),Z1735,Z1735⟩,(R u49 Z2576 49)⟩,⟨⟨Z185,(R Z4326 u96 96),Z185,Z185⟩,⟨(R u84 Z1032 84),(R Z5243 u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u45 Z1880 45),(R (R Z6932 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2852⟩,⟨⟨(R u103 Z345 103),(R (R Z4667 u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R Z5499 u112 112) u120 120),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R (R Z7404 u16 16) u80 80) u108 108),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3335⟩,⟨⟨Z518,(R (R Z4887 u62 62) u126 126),Z518,Z518⟩,⟨(R u124 Z1449 124),(R (R Z5691 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2306 45),(R Z7641 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4074,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5123 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,(R Z6475 u24 24),Z1763,Z1763⟩,(R u113 Z2617 113)⟩,⟨⟨Z263,Z4386,Z263,Z263⟩,⟨(R u93 Z1082 93),(R Z5273 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,(R (R Z7069 u16 16) u80 80),Z1948,Z1948⟩,(R u124 Z2975 124)⟩,⟨⟨Z391,Z4734,Z391,Z391⟩,⟨Z1321,(R (R Z5549 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2159,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),Z2159,Z2159⟩,Z3399⟩,⟨⟨Z551,Z4953,Z551,Z551⟩,⟨(R u93 Z1485 93),(R Z5732 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R Z7690 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4130,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z925 84),Z5159,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1821,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1821,Z1821⟩,(R u113 Z2708 113)⟩,⟨⟨Z288,(R Z4470 u96 96),Z288,Z288⟩,⟨Z1135,Z5424,Z1135,Z1135⟩,⟨Z1974,(R (R Z7193 u16 16) u80 80),Z1974,Z1974⟩,(R u124 Z3029 124)⟩,⟨⟨Z465,(R Z4773 u96 96),Z465,Z465⟩,⟨Z1360,(R Z5598 u96 96),Z1360,Z1360⟩,⟨Z2209,(R (R Z7447 u16 16) u80 80),Z2209,Z2209⟩,Z3464⟩,⟨⟨Z574,(R Z5005 u96 96),Z574,Z574⟩,⟨(R u93 Z1531 93),(R (R Z5777 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R Z7798 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3759⟩⟩,⟨⟨⟨Z159,Z4208,Z159,Z159⟩,⟨Z979,(R Z5218 u120 120),Z979,Z979⟩,⟨Z1837,Z6834,Z1837,Z1837⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z322 u39 39),Z4564,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1172 u24 24),(R Z5457 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2030,Z7315,Z2030,Z2030⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z497,Z4826,Z497,Z497⟩,⟨Z1408,(R (R Z5636 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2247,(R (R (R Z7470 u16 16) u80 80) u108 108),Z2247,Z2247⟩,Z3533⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z5049 u62 62) u112 112) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6011,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2529 49),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27983 ok27983)
