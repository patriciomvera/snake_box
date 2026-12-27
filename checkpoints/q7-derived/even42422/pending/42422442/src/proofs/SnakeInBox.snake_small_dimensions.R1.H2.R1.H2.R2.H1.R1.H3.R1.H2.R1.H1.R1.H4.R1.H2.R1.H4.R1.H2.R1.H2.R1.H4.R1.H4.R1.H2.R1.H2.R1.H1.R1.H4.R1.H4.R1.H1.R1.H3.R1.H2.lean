import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s15163 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 963875879145537600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4362592303) (lf 3522833) (lf 7895918115857467949080)) (node (node (lf 9731956873) (lf 828744800177422358) (lf 9731956873) (lf 9731956873)) (lf 57729259970569) (lf 3359067) (lf 864777994169057310)) (node (lf 122058542669974) (lf 53332287348809) (lf 117653516083244) (lf 900812290088566824)) (node (lf 1433745) (lf 7047258181) (lf 711647911599128592) (lf 864786791067549742))) (node (node (node (lf 1543577607) (lf 1144031961552699468) (lf 1543577607) (lf 1543577607)) (lf 12819226783) (lf 3522861) (lf 1008889885857513496)) (node (node (lf 47832447000599) (lf 11140923430) (lf 47832447000599) (lf 47832447000599)) (lf 12249052440094493458500) (lf 3309929) (lf 864777994169122846)) (node (lf 100616656707719) (lf 761931) (lf 107215269232704) (lf 95662612267052)) (node (lf 65424633159703) (lf 7449960523) (lf 963849490866208784) (lf 8265105211006091182126))) (node (node (node (lf 92919001391241) (lf 90169080578056) (lf 92919001391241) (lf 92919001391241)) (lf 1614019) (lf 3359035) (lf 1143997876691959832)) (node (node (lf 118208171532423) (lf 135253218738246) (lf 118208171532423) (lf 118208171532423)) (lf 5436448785) (lf 79170474893328) (lf 8265006123018195828766)) (node (lf 31338833158153) (lf 8523620447) (lf 117653516156995) (lf 900825483422728236)) (node (lf 31339772715033) (lf 16577650871) (lf 963849490866274320) (lf 117653516156980))) (node (node (node (lf 2080497675) (lf 882780300735184904) (lf 2080497675) (lf 2080497675)) (lf 963880284776317062) (lf 3490125) (lf 1008889885857775640)) (node (node (lf 101715094462601) (lf 107759522152516) (lf 101715094462601) (lf 101715094462601)) (lf 1531274456747122756) (lf 86866519416862) (lf 783718697629237288)) (node (lf 164929764409380) (lf 70925010329681) (lf 684626311150501904) (lf 1144031961552699436)) (node (lf 516147) (lf 115457101795695841518534718) (lf 9371846788543219826704) (lf 7896107283534492270646)))) (node (node (node (node (lf 1597575) (lf 1008911876090396736) (lf 1597575) (lf 1597575)) (lf 4228309023) (lf 3359007) (lf 6420223625954293252120)) (node (node (lf 10109185075051814371347) (lf 91270471270436) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 57730333745161) (lf 3490139) (lf 963857187447603230)) (node (lf 1351843) (lf 48933972287513) (lf 1008901980485607470) (lf 92364614500392)) (node (lf 105564794585232) (lf 7449944167) (lf 756683905725431824) (lf 9371810776238875213870))) (node (node (node (lf 11208302727) (lf 13153894427) (lf 11208302727) (lf 11208302727)) (lf 1581121) (lf 3522863) (lf 7084333434206809341976)) (node (node (lf 47832447049751) (lf 107764488110136) (lf 47832447049751) (lf 47832447049751)) (lf 1495245658989871172) (lf 3187075) (lf 1008893184392462366)) (node (lf 6715398561535624495238) (lf 680011) (lf 1008911876090232867) (lf 105557411659820)) (node (lf 101717107957911) (lf 8523735087) (lf 6715398548333900709904) (lf 100060658843700))) (node (node (node (lf 1138699) (lf 108860778528776) (lf 1138699) (lf 1138699)) (lf 46734412161093) (lf 3350935) (lf 7896026202248525037592)) (node (node (lf 7896026202252887867526) (lf 14496563288) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 44535388905489) (lf 819738699561877528) (lf 86867056361502)) (node (lf 12416524455) (lf 6376054815) (lf 139646433067075) (lf 1008911876090232876)) (node (lf 35737953443865) (lf 2023641) (lf 7379517363785671557136) (lf 123151745450036))) (node (node (node (lf 96217938927759) (lf 82472901722126) (lf 96217938927759) (lf 96217938927759)) (lf 44535120453701) (lf 3539279) (lf 9371909843336049639448)) (node (lf 14563877001) (lf 103367511432038939215151174) (lf 1144001175226966046) (lf 864783491727261736)) (node (lf 61026049810447) (lf 12986944728738600517712) (lf 684626313297985552) (lf 95662612316206)) (node (lf 417835) (lf 17114579134) (lf 963849490866536464) (lf 1008906378532192310)))) (node (node (node (node (lf 1335443) (lf 9371954901322555981888) (lf 1335443) (lf 1335443)) (lf 8523341855) (lf 3490079) (lf 7895963151853741735960)) (node (node (lf 12013723795) (lf 118758262374436) (lf 12013723795) (lf 12013723795)) (lf 972888033719779464) (lf 3408225) (lf 6715398556030482104350)) (node (lf 29140078370853) (lf 119311441666201) (lf 864791188510081078) (lf 963862685006069800)) (node (lf 100067571941522) (lf 16577781959) (lf 7895963147455695224848) (lf 9371846805035894243374))) (node (node (node (lf 11208417415) (lf 14496235547) (lf 11208417415) (lf 11208417415)) (lf 1441222253865320508) (lf 3473717) (lf 8264925054926368129048)) (node (node (lf 87421443301511) (lf 13153992772) (lf 87421443301511) (lf 87421443301511)) (lf 7449747471) (lf 3383707) (lf 819741999237611550)) (node (lf 8486322024707295297670) (lf 1827027) (lf 109964249628744) (lf 117653515960364)) (node (lf 9076626847213796245654) (lf 69826975162423) (lf 7895990169053459496976) (lf 900825483422728244))) (node (node (node (lf 11476787339) (lf 6125057697579801018376) (lf 11476787339) (lf 11476787339)) (lf 97926681115943859833552900) (lf 3506497) (lf 864774696976515096)) (node (node (lf 31337759301641) (lf 16509747310) (lf 31337759301641) (lf 31337759301641)) (lf 5839167571) (lf 1008889885857701912) (lf 963857187447930910)) (node (lf 1400875) (lf 15101321431) (lf 123158389325908) (lf 5637767212)) (node (lf 12416639129) (lf 1040507) (lf 8264961079325340647440) (lf 1144037459110920244))) (node (node (node (lf 783713206245908618) (lf 9530114062) (lf 783713206245908618) (lf 783713206245908618)) (lf 48933703852103) (lf 3473749) (lf 7084306415907579953182)) (node (lf 1302559) (lf 9076798002144061571270) (lf 864783498371137576) (lf 9371765736944066543656)) (node (lf 11142328850567594852366) (lf 12987084341976316444752) (lf 9371630615761105649680) (lf 1144009971319865390)) (node (lf 1564851) (lf 3482023) (lf 9371954874934276915216) (lf 1144014369366638646)))) (node (node (node (node (lf 4630585349) (lf 1144024264971288648) (lf 4630585349) (lf 4630585349)) (lf 17114341567) (lf 3391789) (lf 864774695634173976)) (node (node (lf 17044108140563) (lf 11006902308) (lf 17044108140563) (lf 17044108140563)) (lf 630859) (lf 3514795) (lf 7895990176750040891422)) (node (lf 1351842) (lf 14564270233) (lf 1008906378532118582) (lf 9371954888128416448552)) (node (lf 1387141674337476658) (lf 13282128667113555558440) (lf 864770297587662864) (lf 1144009971320061998))) (node (node (node (lf 79790579942186610048679940) (lf 1107993268392067099) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 565315) (lf 3408183) (lf 83567984410648)) (node (node (lf 118207768879239) (lf 13154385988) (lf 118207768879239) (lf 118207768879239)) (lf 12322920488879407054862) (lf 3506559) (lf 7379562407478526738462)) (node (lf 57727112241189) (lf 6241820749) (lf 1008916280780783688) (lf 100061195714604)) (node (lf 31339772813353) (lf 17114783959) (lf 864770297587728400) (lf 1008911876090232884))) (node (node (node (lf 17043571204107) (lf 747672311913824264) (lf 17043571204107) (lf 17043571204107)) (lf 5839069255) (lf 3375437) (lf 900803493458673688)) (node (node (lf 1261056277933662216) (lf 828752498369429540) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 12544200349672429731908) (lf 86865915314206) (lf 9371909846634584522782)) (node (lf 11745452171) (lf 14967038111) (lf 1144031966183538774) (lf 117653516222508)) (node (lf 516157) (lf 70927023792239) (lf 864770298930003984) (lf 7896071254737473241142))) (node (node (node (lf 44531361898505) (lf 10066984982) (lf 44531361898505) (lf 44531361898505)) (lf 57729796874309) (lf 3408215) (lf 8264898036627138740254)) (node (lf 10551960982613777399822) (lf 1777753) (lf 1008898686447255592) (lf 7896071247040891846696)) (node (lf 12953444521) (lf 1843416) (lf 711647909451644944) (lf 7896026214343152943150)) (node (lf 4362575917) (lf 3293449) (lf 711652307498156056) (lf 900825483691229248))))) (node (node (node (node (node (lf 1138823) (lf 1008911876090331200) (lf 1138823) (lf 1138823)) (lf 4362592287) (lf 3358995) (lf 8264852997332330070040)) (node (node (lf 1187983) (lf 828744802190688278) (lf 1187983) (lf 1187983)) (lf 57730333810761) (lf 3391835) (lf 900806791724892190)) (node (lf 122058542669966) (lf 53332287348761) (lf 864786790262095907) (lf 7896107275837910876200)) (node (lf 1581225) (lf 7047258149) (lf 7895918111459421437968) (lf 864786791604420654))) (node (node (node (lf 2617319431) (lf 1008923970718318676) (lf 2617319431) (lf 2617319431)) (lf 17114325167) (lf 3359023) (lf 1143997876691894296)) (node (node (lf 30238650327059) (lf 11140972582) (lf 30238650327059) (lf 30238650327059)) (lf 12249052440094493458500) (lf 3342697) (lf 86866519293982)) (node (lf 127005875314855) (lf 778323) (lf 105558753960000) (lf 963865983540641836)) (node (lf 93694038668630720082395158) (lf 8523735147) (lf 1008885487811002384) (lf 9371909855430677545006))) (node (node (node (lf 110511187435657) (lf 91268592222216) (lf 110511187435657) (lf 110511187435657)) (lf 1630403) (lf 3391803) (lf 7084369463003828371480)) (node (node (lf 118209782210711) (lf 852048) (lf 118209782210711) (lf 118209782210711)) (lf 6510223433) (lf 1008885487811190800) (lf 9371810767442782191646)) (node (lf 57728185999397) (lf 6510338079) (lf 123156241842252) (lf 105558217064492)) (node (lf 35737953542185) (lf 140204310323415) (lf 1008885487811067920) (lf 123151745384500))) (node (node (node (lf 3154370575) (lf 972852292208951304) (lf 3154370575) (lf 3154370575)) (lf 1035937878814244998) (lf 3539277) (lf 1143997876692156440)) (node (node (lf 119307280507017) (lf 972885278631592004) (lf 119307280507017) (lf 119307280507017)) (lf 1761367) (lf 86867056287774) (lf 783718699776720936)) (node (lf 164930771066922) (lf 70925010313297) (lf 6420151563962208682000) (lf 1144037459110920236)) (node (lf 516139) (lf 17114775774) (lf 79170474967056) (lf 9371846809433940754486)))) (node (node (node (node (lf 1204363) (lf 1144019866924777536) (lf 1204363) (lf 1204363)) (lf 8523341879) (lf 3408159) (lf 7379454317788934766616)) (node (node (lf 1237139) (lf 101166076067876) (lf 1237139) (lf 1237139)) (lf 119310502125765) (lf 3539291) (lf 1008893184392396830)) (node (lf 1368227) (lf 53332287234073) (lf 5637693492) (lf 963862685006004264)) (node (lf 3691421747) (lf 7047274567) (lf 7379454313390888255504) (lf 900815588086579246))) (node (node (node (lf 10134610055) (lf 13154345028) (lf 10134610055) (lf 10134610055)) (lf 1441187619047702584) (lf 3375413) (lf 783709903146827800)) (node (node (lf 87421443301523) (lf 12348883000) (lf 87421443301523) (lf 87421443301523)) (lf 1495245659191222340) (lf 3219847) (lf 1144001175226843166)) (node (lf 8486322024707362447522) (lf 679963) (lf 1008911876090257472) (lf 109955995041836)) (node (lf 101717107859607) (lf 2023543) (lf 7084333429808762830864) (lf 963870381587218484))) (node (node (node (lf 1171595) (lf 9127657480) (lf 1171595) (lf 1171595)) (lf 55531042086981) (lf 3375425) (lf 8264961083723387158552)) (node (node (lf 7896026205551489900678) (lf 901224) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 53331750395921) (lf 864774695835664408) (lf 963857187447865374)) (node (lf 11342766217) (lf 1040479) (lf 117653516222531) (lf 1144019866924613676)) (node (lf 106115288719529) (lf 2023609) (lf 819734302119346192) (lf 139646433132596))) (node (node (node (lf 96217938911371) (lf 6789077437138304417806) (lf 96217938911371) (lf 96217938911371)) (lf 48933166964805) (lf 3375445) (lf 9371954879332323426328)) (node (lf 972878684850667656) (lf 103366625961301253300994070) (lf 1144021518340046878) (lf 1008898681950601256)) (node (lf 61026049777679) (lf 12987084341976450695256) (lf 684626313834856464) (lf 95663149187118)) (node (lf 417819) (lf 70927023611969) (lf 1143993478645710864) (lf 1144014369366573110)))) (node (node (node (node (lf 1597587) (lf 109956800544840) (lf 1597587) (lf 1597587)) (lf 12953575607) (lf 3522847) (lf 8264898033328603856920)) (node (node (lf 1253523) (lf 11006705700) (lf 1253523) (lf 1253523)) (lf 110514207752328) (lf 3440993) (lf 7084333437505344225310)) (node (lf 29140078338053) (lf 14564384921) (lf 100060658950198) (lf 1008898681950863400)) (node (lf 31339638579237) (lf 16577781927) (lf 8264898028930557345808) (lf 95663149383726))) (node (node (node (lf 13356032135) (lf 14496522328) (lf 13356032135) (lf 13356032135)) (lf 1441222253865320504) (lf 3506485) (lf 9371729699350954491928)) (node (node (lf 100615985504407) (lf 118760409858116) (lf 100615985504407) (lf 100615985504407)) (lf 7449698375) (lf 3408255) (lf 7896026205547059920926)) (node (lf 1384489) (lf 14899888330) (lf 109964249694280) (lf 123151745187884)) (node (lf 9076653869361651826838) (lf 69826975031351) (lf 8264925050528321617936) (lf 105558217064500))) (node (node (node (lf 1187979) (lf 6789140484234552836104) (lf 1187979) (lf 1187979)) (lf 13423386818) (lf 3522881) (lf 7896071238244798824472)) (node (node (lf 1261056275853262856) (lf 1048686) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 7718215763) (lf 1143997876692082712) (lf 1008893184392724510)) (node (lf 3154485291) (lf 17114603743) (lf 139646433132611) (lf 117653516156972)) (node (lf 12953526425) (lf 1007731) (lf 9371765723749927010320) (lf 7379562420672666271798))) (node (node (node (lf 783713206245908614) (lf 9530310670) (lf 783713206245908614) (lf 783713206245908614)) (lf 57729796874311) (lf 3490133) (lf 7379454321087469649950)) (node (lf 10551816850382935736334) (lf 8191327264458147414166) (lf 900827139132686376) (lf 7379562412976084877352)) (node (lf 11745452175) (lf 15101313240) (lf 6198817656675055681552) (lf 7084369475098456277038)) (node (lf 1466539) (lf 3514795) (lf 6198817661073102192664) (lf 8265105215404137693238)))) (node (node (node (node (lf 4630814725) (lf 117653516222540) (lf 4630814725) (lf 4630814725)) (lf 12819292335) (lf 3440941) (lf 83567984345112)) (node (node (lf 17044108140551) (lf 101166210285606) (lf 17044108140551) (lf 17044108140551)) (lf 7181279307) (lf 3539297) (lf 8264925058224903012382)) (node (lf 30239724216359) (lf 1008925627905540248) (lf 900825483422752832) (lf 95661001654316)) (node (lf 1387141674337476644) (lf 13282128667113555558440) (lf 900799095143497744) (lf 963865983540953134))) (node (node (node (lf 79791760605864921497911300) (lf 107760730013723) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 581699) (lf 3424567) (lf 83568521281560)) (node (node (lf 100615985488019) (lf 13288210502) (lf 100615985488019) (lf 100615985488019)) (lf 12322920488879004368910) (lf 3539327) (lf 864777994974527518)) (node (lf 31338833174537) (lf 1826911) (lf 1144024264971190339) (lf 963870381587218476)) (node (lf 31339772813337) (lf 17114783927) (lf 900799095143563280) (lf 1144019866924613684))) (node (node (node (lf 25840603766799) (lf 828737105206640648) (lf 25840603766799) (lf 25840603766799)) (lf 127008023060679) (lf 3391821) (lf 9371846792941266337816)) (node (node (lf 10268893321) (lf 828753597881057318) (lf 10268893321) (lf 10268893321)) (lf 1531274456747122770) (lf 819741998096760862) (lf 9371954882630858309662)) (node (lf 95668988559498) (lf 17114587295) (lf 1144037459110920259) (lf 123151745450028)) (node (lf 499755) (lf 115457138711704186634747998) (lf 7896071233846752313360) (lf 8265006136212335362102))) (node (node (node (lf 149538950225934) (lf 135249997512726) (lf 149538950225934) (lf 149538950225934)) (lf 44535120437257) (lf 3424599) (lf 9371702681051725103134)) (node (lf 86441664369572064459407374) (lf 53332287348821) (lf 1008898681950724136) (lf 8265006128515753967656)) (node (lf 11745435793) (lf 843877) (lf 6715326490739862650896) (lf 8264961095818015064110)) (node (lf 4094074925) (lf 3326217) (lf 6715326495137909162008) (lf 900825484228100160))))) (node (node (node (node (node (lf 1204359) (lf 1144019866924712000) (lf 1204359) (lf 1204359)) (lf 8523358271) (lf 3424537) (lf 9371657641756916432920)) (node (node (lf 9731956873) (lf 828744803398647830) (lf 9731956873) (lf 9731956873)) (lf 48933703852041) (lf 3440987) (lf 86866519228446)) (node (lf 303139) (lf 53332287332425) (lf 95662612439086) (lf 8265042157312772997160)) (node (lf 1384593) (lf 6778560549) (lf 8264852992934283558928) (lf 7896071250339426730030))) (node (node (node (lf 1543626759) (lf 1144031961552699476) (lf 1543626759) (lf 1543626759)) (lf 17114325151) (lf 3457327) (lf 783709901536215064)) (node (node (lf 47830836371475) (lf 135251071254566) (lf 47830836371475) (lf 47830836371475)) (lf 1495239061920104516) (lf 3482023) (lf 86867056164894)) (node (lf 127005875364007) (lf 778315) (lf 107215269298240) (lf 1008901980485435436)) (node (lf 93696104730989123407855654) (lf 69826438291503) (lf 1143993478645383184) (lf 9371954891426951331886))) (node (node (node (lf 900812294115631238) (lf 101164197019656) (lf 900812294115631238) (lf 900812294115631238)) (lf 1663171) (lf 3440955) (lf 819738700165857304)) (node (node (lf 7895918115861830975622) (lf 16509747280) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 6510223377) (lf 711652308504789016) (lf 900806791993557022)) (node (lf 57727112224777) (lf 778327) (lf 123151745384515) (lf 105558753935404)) (node (lf 35737953542169) (lf 140204310323383) (lf 1143993478645448720) (lf 139646433067060))) (node (node (node (lf 87420906365067) (lf 74773770665992) (lf 87420906365067) (lf 87420906365067)) (lf 1035945575395639430) (lf 3359055) (lf 1143997876692221976)) (node (node (lf 119309428007063) (lf 118754235842640) (lf 119309428007063) (lf 119309428007063)) (lf 65426915254343) (lf 963857187447791646) (lf 8264925063722461151272)) (node (lf 164930771066916) (lf 70925010280529) (lf 684626311687372816) (lf 819750793317351470)) (node (lf 516123) (lf 17114775742) (lf 963849490866470928) (lf 100061195894838)))) (node (node (node (node (lf 1335435) (lf 8265105220901695832128) (lf 1335435) (lf 1335435)) (lf 4228243487) (lf 3440927) (lf 756688305382555672)) (node (node (lf 1466515) (lf 107763145932836) (lf 1466515) (lf 1466515)) (lf 119310502125705) (lf 3318163) (lf 1144001175226777630)) (node (lf 1400995) (lf 15101272279) (lf 117653516083252) (lf 1008898681950797864)) (node (lf 3557187603) (lf 7047274535) (lf 756683907336044560) (lf 7896107279136445759534))) (node (node (node (lf 11208351879) (lf 13288128539) (lf 11208351879) (lf 11208351879)) (lf 11806492703664705601592) (lf 3391797) (lf 783709903683698712)) (node (node (lf 100615582834835) (lf 135252279214136) (lf 100615582834835) (lf 100615582834835)) (lf 7449747527) (lf 3416479) (lf 7084369466302363254814)) (node (lf 8486285992611741450374) (lf 614427) (lf 1144019866924638272) (lf 5100699692)) (node (lf 135802102669479) (lf 69826975260759) (lf 783705505100316688) (lf 1008906378532012084))) (node (node (node (lf 1400971) (lf 135249057988616) (lf 1400971) (lf 1400971)) (lf 46734412128261) (lf 3408193) (lf 9371765728147973521432)) (node (node (lf 7896026205551422750854) (lf 16509747304) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 53331750363153) (lf 83567984533528) (lf 1008893184392658974)) (node (lf 11342749833) (lf 778271) (lf 117660831105108) (lf 109956263641132)) (node (lf 106115288719513) (lf 1777849) (lf 819734302656217104) (lf 1008923970718318644))) (node (node (node (lf 96217938911367) (lf 90169483231246) (lf 96217938911367) (lf 96217938911367)) (lf 57729259987013) (lf 3391829) (lf 6420223629252828135454)) (node (lf 253979) (lf 103367511432038939215151126) (lf 92369915838504) (lf 1144006672784982056)) (node (lf 11142112669538808283150) (lf 12987084341976450695248) (lf 7895891089861657165840) (lf 963865983540690990)) (node (lf 352283) (lf 3293443) (lf 8265105194513416765456) (lf 963870381587464246)))) (node (node (node (node (lf 873787397950750854) (lf 963880277192048712) (lf 873787397950750854) (lf 873787397950750854)) (lf 12953575599) (lf 3162407) (lf 9371702677753190219800)) (node (node (lf 1245330) (lf 11006754852) (lf 1245330) (lf 1245330)) (lf 972888033719779464) (lf 3473761) (lf 783713201681711134)) (node (lf 55528894341157) (lf 15101272265) (lf 100061195821110) (lf 8265105207707556298792)) (node (lf 11363464596172608782372) (lf 15503777959) (lf 9371702673355143708688) (lf 963865983540887598))) (node (node (node (lf 1122313) (lf 747687706351681572) (lf 1122313) (lf 1122313)) (lf 1441222253865304120) (lf 3522869) (lf 819738698689445912)) (node (node (lf 118208171548823) (lf 13154189380) (lf 118208171548823) (lf 118208171548823)) (lf 12322920488879407054918) (lf 3441023) (lf 8264961087021922041886)) (node (lf 31338833174565) (lf 6510321749) (lf 963880277192015939) (lf 139646432870444)) (node (lf 1515577) (lf 65427854778423) (lf 9371729694952907980816) (lf 105558753935412))) (node (node (node (lf 1179786) (lf 738665112659066888) (lf 1179786) (lf 1179786)) (lf 1614018) (lf 3547567) (lf 8265006119719660945432)) (node (node (lf 1261056277933662230) (lf 6789149506826970382372) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 117661905731730) (lf 756694358199435294) (lf 1144001175227105310)) (node (lf 3020251147) (lf 15101321375) (lf 1008923970718318659) (lf 123151745384492)) (node (lf 12416524441) (lf 1007723) (lf 7379562399781945344016) (lf 864791189114060854))) (node (node (node (lf 783713206178758790) (lf 135249460641806) (lf 783713206178758790) (lf 783713206178758790)) (lf 57729259986953) (lf 3539285) (lf 756691603917439006)) (node (lf 10551960965571011592206) (lf 9076770979996205891734) (lf 963862685005930536) (lf 864783492532666408)) (node (lf 11745419407) (lf 15101313240) (lf 711647908914774032) (lf 7379517380278345973806)) (node (lf 12752142506) (lf 3547567) (lf 711652306961285144) (lf 9371909859828724056118)))) (node (node (node (node (lf 1105927) (lf 139646433132620) (lf 1105927) (lf 1105927)) (lf 12819292319) (lf 3457325) (lf 83568521216024)) (node (node (lf 30238650343447) (lf 107763280150566) (lf 30238650343447) (lf 30238650343447)) (lf 13624688778) (lf 3309923) (lf 9371729702649489375262)) (node (lf 88859811084653856798556166) (lf 778333) (lf 900827140743299136) (lf 819750793317302316)) (node (lf 30239992635415) (lf 1621353597059530792) (lf 79169937834000) (lf 1008901980485746734))) (node (node (node (lf 79791760605869319544422404) (lf 118755846742104) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 614467) (lf 3506487) (lf 963853888912785432)) (node (node (lf 118208171532435) (lf 118760544075846) (lf 118208171532435) (lf 118208171532435)) (lf 5436448841) (lf 684626312694005776) (lf 864777995511398430)) (node (lf 57728185999399) (lf 6510338135) (lf 1144024269602144328) (lf 1008906378532012076)) (node (lf 35737953558569) (lf 16577781975) (lf 79169937899536) (lf 109956263641140))) (node (node (node (lf 2080514063) (lf 882780299124572168) (lf 2080514063) (lf 2080514063)) (lf 118210990497927) (lf 3440973) (lf 83568521478168)) (node (node (lf 12416393367) (lf 972885277557784644) (lf 12416393367) (lf 12416393367)) (lf 1531272257522516036) (lf 864777994370547742) (lf 92364077367336)) (node (lf 1351112876580225060) (lf 1144037465621446814) (lf 5829855753602429288464) (lf 139646433132588)) (node (lf 499739) (lf 115457138711704186634616894) (lf 8265006115321614434320) (lf 9371810780636921724982))) (node (node (node (lf 1225023080250851336) (lf 10067378198) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 57730333745221) (lf 3490135) (lf 86864908615710)) (node (lf 104464276177038) (lf 48934106603593) (lf 1008913530189774888) (lf 9371810772940340330536)) (node (lf 1433769) (lf 106994141370981130044981282) (lf 7084261372214724771856) (lf 9371765740242601426990)) (node (lf 1564735) (lf 3457297) (lf 7084261376612771282968) (lf 9371846814931498893376))))) (node (node (node (node (node (lf 1335431) (lf 963875879145603136) (lf 1335431) (lf 1335431)) (lf 4228309039) (lf 3490073) (lf 756688303235072024)) (node (node (lf 1187977) (lf 972859991474765846) (lf 1187977) (lf 1187977)) (lf 57729796874249) (lf 3473755) (lf 86867056099358)) (node (lf 319523) (lf 53332287332377) (lf 1008901980485435427) (lf 9371846801737359360040)) (node (lf 1581201) (lf 1892455) (lf 9371657637358869921808) (lf 8265006131814288850990))) (node (node (node (lf 2617368583) (lf 9371954913417183887446) (lf 2617368583) (lf 2617368583)) (lf 9371810785588483047582) (lf 3506479) (lf 6715398552731947221016)) (node (node (lf 47830836371463) (lf 11141120038) (lf 47830836371463) (lf 47830836371463)) (lf 1495245659191222346) (lf 3449251) (lf 963857187447668766)) (node (lf 127005875298439) (lf 1007711) (lf 963875879145463872) (lf 1144009971319816236)) (node (lf 93696104730989123407855638) (lf 7449927727) (lf 783705503489703952) (lf 864791188308672564))) (node (node (node (lf 900812294652502150) (lf 107761266884616) (lf 900812294652502150) (lf 900812294652502150)) (lf 1728707) (lf 3506491) (lf 819738700702728216)) (node (node (lf 7896026205551489900690) (lf 1048656) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 53331750395977) (lf 783709901133471768) (lf 9371846796239801221150)) (node (lf 57728185999369) (lf 8523604055) (lf 123158389325900) (lf 963875879145439276)) (node (lf 31339638497305) (lf 140204310192311) (lf 7084369458605781860368) (lf 117653516222516))) (node (node (node (lf 87420906365063) (lf 972852293282758664) (lf 87420906365063) (lf 87420906365063)) (lf 1646665) (lf 3457359) (lf 8265105198911463276568)) (node (lf 12416393353) (lf 65426915254295) (lf 1008893184392585246) (lf 9371729708147047514152)) (node (lf 1433647) (lf 106390194929471084095537232) (lf 7084234350616960499728) (lf 864786790262145070)) (node (lf 1007679) (lf 140204243140798) (lf 1143993478645645328) (lf 963870381587398710)))) (node (node (node (node (lf 1597579) (lf 9371909865326282195008) (lf 1597579) (lf 1597579)) (lf 8523341871) (lf 3473695) (lf 756688305919426584)) (node (node (lf 1728659) (lf 11006509092) (lf 1728659) (lf 1728659)) (lf 118760746303684) (lf 3375457) (lf 783713200071098398)) (node (lf 1466531) (lf 14564384969) (lf 123151745310772) (lf 1144006672785178664)) (node (lf 7717953587) (lf 7986864231) (lf 756683907872915472) (lf 8265042160611307880494))) (node (node (node (lf 13355835527) (lf 13288562758) (lf 13355835527) (lf 13355835527)) (lf 11806492703664705601592) (lf 3424565) (lf 7895990173451506008088)) (node (node (lf 118207768879251) (lf 108864805060676) (lf 118207768879251) (lf 118207768879251)) (lf 5436399631) (lf 3359103) (lf 819741998700740638)) (node (lf 8486322021408760414342) (lf 104576584825608356753915930) (lf 109956263641155) (lf 5637570604)) (node (lf 9076653869361651925158) (lf 69826975260727) (lf 783705505637187600) (lf 1144014369366392884))) (node (node (node (lf 1663115) (lf 9127854088) (lf 1663115) (lf 1663115)) (lf 97926681079912863791333380) (lf 3473729) (lf 864774696439644184)) (node (node (lf 1253401) (lf 1048680) (lf 1253401) (lf 1253401)) (lf 1728595) (lf 83568521404440) (lf 1144001175227039774)) (node (lf 828755251310133384) (lf 8523603999) (lf 123151745450051) (lf 1008916274136809516)) (node (lf 12953526455) (lf 16510550200) (lf 7896026197850478526480) (lf 1144031961552699444))) (node (node (node (lf 783705509597364358) (lf 91268994875406) (lf 783705509597364358) (lf 783705509597364358)) (lf 40136939708425) (lf 3424597) (lf 6715371534432717832222)) (node (lf 221203) (lf 119311441649815) (lf 783718705078321192) (lf 8264961092519480180776)) (node (lf 11142328850567594852390) (lf 12987084341976450662480) (lf 8264825971336519286800) (lf 1008901980485484590)) (node (lf 94905178124558540946620442) (lf 3449251) (lf 9371909838938003128336) (lf 1008906378532257846)))) (node (node (node (node (lf 2483101701) (lf 1144024264971223112) (lf 2483101701) (lf 2483101701)) (lf 12953575583) (lf 3375405) (lf 83566373732376)) (node (node (lf 1237015) (lf 135250937036836) (lf 1237015) (lf 1237015)) (lf 118760746287240) (lf 3490145) (lf 783713202218582046)) (node (lf 11275640994) (lf 15101272217) (lf 963870381587324982) (lf 9371909852132142661672)) (node (lf 11363464596172608782372) (lf 135255433986214) (lf 79168327221264) (lf 1008901980485681198))) (node (node (node (lf 22541666230281) (lf 972885277557686299) (lf 22541666230281) (lf 22541666230281)) (lf 12953567416) (lf 3359031) (lf 864774695634239512)) (node (node (lf 100615582834823) (lf 135253084520516) (lf 100615582834823) (lf 100615582834823)) (lf 12322848423588385046542) (lf 3473791) (lf 9371765731446508404766)) (node (lf 22542605918217) (lf 6510321741) (lf 963880284506996808) (lf 100060658843692)) (node (lf 35737953558581) (lf 17114783975) (lf 819734300642934800) (lf 963875879145439284))) (node (node (node (lf 1171471) (lf 6789149491433807593480) (lf 1171471) (lf 1171471)) (lf 1630279) (lf 3195205) (lf 9371810764144247308312)) (node (node (lf 10330573028832560988168) (lf 747687705076613156) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12544200349672429731908) (lf 756691603313459230) (lf 8265105202209998159902)) (node (lf 7181017131) (lf 17114587351) (lf 1144031961552699459) (lf 139646433067052)) (node (lf 864792845495894168) (lf 2089087) (lf 864770298393133072) (lf 864791189650931766))) (node (node (node (lf 1187857) (lf 9530507278) (lf 1187857) (lf 1187857)) (lf 48933703852101) (lf 3359063) (lf 756691604454309918)) (node (lf 10551960982613777399830) (lf 9076798002144061472918) (lf 963877533915988008) (lf 864783493069537320)) (node (lf 855780147877691534) (lf 1843422) (lf 6420178585559972954128) (lf 819750795330633774)) (node (lf 4362575925) (lf 3211529) (lf 6420178589958019465240) (lf 9371954895824997842998)))) (node (node (node (node (lf 1006706695) (lf 1008923970718318668) (lf 1006706695) (lf 1006706695)) (lf 17114325175) (lf 3506477) (lf 963853888912719896)) (node (node (lf 47830836387863) (lf 11140726822) (lf 47830836387863) (lf 47830836387863)) (lf 44535388921925) (lf 3178857) (lf 819741997224329246)) (node (lf 127005338443943) (lf 761939) (lf 105558217089088) (lf 864786790262095916)) (node (lf 65424633258007) (lf 1621353596925313064) (lf 79170474704912) (lf 1144009971320127534))) (node (node (node (lf 84122371432583) (lf 78074452492296) (lf 84122371432583) (lf 84122371432583)) (lf 680003) (lf 3522871) (lf 1008889885857579032)) (node (node (lf 100615985488007) (lf 13288407110) (lf 100615985488007) (lf 100615985488007)) (lf 6510223437) (lf 79169938022416) (lf 7896071241543333707806)) (node (lf 57727112241161) (lf 794719) (lf 5637767235) (lf 1144014369366392876)) (node (lf 35737953558553) (lf 16577781943) (lf 79170474770448) (lf 5637767220))) (node (node (node (lf 3154255887) (lf 7969876220142187741192) (lf 3154255887) (lf 3154255887)) (lf 127008023044231) (lf 3457357) (lf 963853888912982040)) (node (node (lf 14563877015) (lf 107759119499332) (lf 14563877015) (lf 14563877015)) (lf 1531274456545771588) (lf 900827138461597726) (lf 1008898681950535720)) (node (lf 1351112876580225060) (lf 1843297) (lf 6198790635077291409424) (lf 1008923970718318636)) (node (lf 1007677) (lf 115457138711704186097745982) (lf 9371810759746200797200) (lf 900819986133090358))) (node (node (node (lf 149538950225928) (lf 747680006884605974) (lf 149538950225928) (lf 149538950225928)) (lf 48933166948361) (lf 3539287) (lf 819741997224263710)) (node (lf 122056462221454) (lf 48934106603545) (lf 1144006675268616232) (lf 900812289551695912)) (node (lf 1581231) (lf 15436628130) (lf 711647911062257680) (lf 7379562416274619760686)) (node (lf 4362592311) (lf 3490065) (lf 711652309108768792) (lf 105558754033728))))))
set_option maxRecDepth 524288 in
private def p15163 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x112c115432f88260cba4c6c0a9069203da4c5c1c903b1262609281ae92db0efc1bf491188c2107a251c20d122111b61e8846c83530afc4b640ef8696128a060c3490181024604881a8811303bc0444985869e2612234c20b08d1261e10b8454930b08441ee4469868e11a24c1c1f9045526061f5834106d525fe04e837085db0bb407b497d8692027c07b497b86060dba4bcc8ff07b90f9e1ad822507cd0cbe14c8339065d23f610b894c8447088c1f2414d876e0dfa083c14d022d03d61a688fd01e901ce039810692ef0d3c07c412d91d208ba019c033025925d6226822a92e7107422742f187720bc24b8c34303b525be101822e8183027c07a40bd817a030400a496d866e250a251c15300be128a061c21d06b2030c080496b867a0d044074969843a02cc07e496786b202d407f496586b202d408044a3841e0ea42514963843a02fc07e49618802126a4afc25b051d076e07c816588120daa0b0c16503b605824aec34106861b0a49fc93f08b9256e16882ff05b525660fc895492af0ee41ab83e692ab054c0b1495385a211124a8c22307d112d625a83dc929f117c207412b872604aa4a6c1d3046d252e217819682e305c421482b8929325240b8494583f6062c0dc8111032a25140b249498822109a4a3c94503350cae0cc842b08661104239832b05b507860fc8941089a08b40f181e102c606644a2c42f0835250620c842d1281250e14c82a69283058c0f48198927f11bc16d493d80020df249dc20507b924e618b8378853f0a7c16b49378756025c0d8493585320a82499c35306e924c621d840c925f08d41ef41a582360692496c299057123be47782b8839f084c0e7823692570d2c14c892692530ea41ef492787be119c15c4443888612e2492c351061a0dd2234c3b307b910a62148468839b084c0e682369223016c07c891107fa103a491c56300c61572475c02b11d506460468190922b06cc250838d07352436220841702c512c61ac8102895b06440fa44a788f20ba21c1c38307f5043608681f4894b006401e437b83660dea1fdc3fb00751276153845f088d04b61ca812c887310e40d34499891607d224bc36b091b100c248448b809a04320d4c1a901911226112835b02050dee250837a890f088407e439f842e03f21cec1d103610dee1cf837b07390e661c08398890b014c00a445586aa040a0a5c02d0295094615f891481e703b407940f981da03e208ec23904a103ee07680fa81ef03b407b40f581da03d2083c10702390f861e883e087bb0f441ee43db87a20f6a1efc3d107bd10fe22a843e88271154209440188aa1002221c4990885120e24c849688e71264239446189321182203c499080d0006246800088bf129422f43fd894a0ff2217c4a7085d100e2568402853b12b414e445b895a116a222c4b1088902262588088886f12c421b437d893a0df2197c48b065d1206242832e888f121c197444589020cba221c489065d100e241832e83df111c0f743ed888a07ba14ec44303dd0226201808880030fb4000415b869a2432086c10d02b504b6085812c8257042c0954245848a0a7208cc109023104a608581288323043c0c842d5848e0b52028c10d00a10f1e10f83c6826300cc0984901815600520a5c14b010a01120bac0290216052c0ba812c808f03a4023446d86822402023c0290296011a039c073073506b608581ad072604aa224c491029312b423640cb8292042c0d580ca87f70fec2248398924303a4023447d86a60dda220c4b1088207ba1fcc10b01950cc61e081b082e70f0417a405182e601440ad412f821604ba17bc22506b6040217ac2f506620bda131c03304c5094e1208252836712341fc41b1836207c40d940818102246a065c03308f9031e0658005018d0eee1dd84aa908b21144908893028222aa490c145028e222a422c84b108a050c42041178212045a48fc2030686242248ec31506f11076252841c88431154210438b87160e6a478c15302e1128e0b883d111e1112622484a28117022c04a406f809601ba48dc04b00a924660d3849f896a10ee253843a84ab090412a407380e6127a237c4a708dd245e100822c849f08e4127491585320cdc151491386b608941f44911859601ea20ac21d08292426484836a878f0d5c1e383e6921f03b4104809d01ed2436076820d00c603e2485c36d121308c4483c49709321142155c35312090a9615283210555241610c83e885db0bb4481c3ef081924061b683df11ff08d42474405894e1012255c21f07c90986121826084c7090c13143f588260db41fa849a881312ac20448fd856e23be1f8840e88cf23bc2334263872a098a255c4b1091d099612182648263042c1ca813088cb12c4232443587ea10d222bc4ab08ad11f61ca812e88ef12c423b43f187e2119a20cc4ad083111ee24c847c87df0fbc23d41f383e605da47dc10d021e07d21ffc3f107fa01ea1f9c3f307fd23e6226842d895a10b247bc245048e0cca47ac2d105b512a616882ec882b02cc080407389521052038c071000601ca479c4bb045a114e1fa845288530fd421448f191da0f7a477c4a5096d23b625b8425894a1092211c4b1084523ae045801491d3112c473c4b1081112be25c84118932104211ac4b1095d08ce19f836c83b308d40ec823286e303b41a1820301ed0dbe1b8831d06dd) (q (ReplayFast.packedGroup 6 0x14c615f82c30a6113ae1a0834309d528761ff80f88a6f0c0c48444f384322532178c2f114351236168848c85e3004c279831305e113ce19f80e9808614dc08c818509e603a42988337117b0afc425c1a909ef0da412cc45f092903a613483cd01d2211412c84f689e7090c45e83cd01d2211445f8849109613ca15ac25905692236181824713ed1546483822e8a870afc1b64539844a255a27ec15b048f10241b4400f801e061c02a40b58486091c189835901690906100822a80130024009c0130129002600482690a72050e0218a1a8013154400980090482003c18c83cd0a72150c08c82491436061445a888d1152050c27e4a1b801e01524c1c44d130506760a980630339212e121824104ea0a04457432f869a03b4168832f13ed09be137884a9433083c42f4a17909e04dc45348ff812e0eac17a48bb83860762258c2cb06d90bce1a0893a84e723fc1b34271806a0a52135c217096102d605a82f284d309a4138824304d609dc45d42718486090413488b104e222ba134c24104d209ca4b2c22112c9237629082490a4909ce12188bc84d309a446e826d11c909a6139826911c5285622482d885e30d5c17840438486090418c8043052927ce1a1820913e50bc6121824705e1284e19f836a803f007c03c8287007528461aa8374855f0abc43a42b385661112246c2990919034601080d10949283e40783a90f092836041891a894b0a04252493b87d624ea039c38d00e5282e4208145027e2222504c3eb1302241c4c64a0784060d0c4854a0580ba0b144f74a0386aa085c0804a01813a243c0dd8546925f0d0449749ff866a0cf44ad89fd88920da24cbc09d0412050248cc18b12312506088888e925308244cb48db841e24a2433c1fb1281217e1a088db06d51df6102820103fe1df22a6c85f04f2219a29bc54d0a6e0bec299454d86020c142a649fb86820d0c19e86d893d7016c4f549f986820d0c2c349f7840625f22c6c58d0aed01b602d806c93eb089c0fa49f382ca0db2384c337066a1c224d5c9ab0e020bec38149ab860a0c0438849798682242a497c97906d9236e497848e91b31ff4182880a91af241c0ec48d580160152445c20508d9216e14088dc90ab0cdc19a87fe8bc70cdc19a87928b170cdc19a85e2859b0b344d5858a90a7214c3288303100d214e18382fb0ca52146183880a8b1b16a449885b082ef05dc4454165881203da0a0c34302ca03da09dc13b0b1a050409c814510a1163609d8147027a21420a0c853027e235209dc13b0b1a04d40a088508b1b236c09b885a8277236446b813b10a90b3616682c70b1927c610682090ee527be1a1820313db0db420480f893d708344b849c3859a0b2c3c549ab85961bfa0edc3430406076a47cc33d05d10cb60a9832c9187081410186da9137054c0b746679356260a24fc49f118504c61048130893f270c333434b91361bbc37581b70df50ae610488f8834b0d2c02f82b8817f082c1d980bf093e0692093c127036127a60ea80ea93cf024c035896891e723cc23449c78386271a4f2c20b017d26661078998832f065c0f489ce93c7044444c49e183ee06624efc76f036e1dea098c40d087604c24eec6cd0d16276e0a98410853b054c0fd829c8263062c0dd813085730ea415c41cb86ba0cca0bcc2171372072c0c88179093126460db899093b306ec0d3494b8316065a05fc347017d0f0618983c1079d0ae614c82c105712466050891887db252c1f649d780ba03024eac8e91261274e0ff89829233082c1d9891908d127461088994931b07fc11749318412263247cc0a90692069c49880f6915723e40cb489b91361eb40e187da913706e40de87b882ef226c455411f823e05da4e7c1f902bd2736001805493970d3c10880f692ef08444bb49c986320a5a4e3c9ab045527160ff822a9387028404e86d690b324c40d140bf87660f8205dc0bf01760052421c2091329067e105834f130a067c07b48419096210c09c8840864f0c9c42bc1f90461151e206840501a9150e2a18547002906be10e81ae8823083c02f83a906960b0414c817083df266420881ee86130c24124832985ae0ca4150432d82c6243420f832d08c20a9a069c03501a5214642b8851028621624e0c2c1137526fe153832905b526f616882ed86920bb24ddc05f00f5249e1a58926913704e444d49b9842e08da081c31305e900ae080802b020526de16a8332934b0d241088469015226924dac143111112a617f84a8826302740d3412b869e243a018c12b026204a401882f4936707fc0df822e936301741ff497388b6250a193c97312b103ce079832701f126be4cf822a92530d2c49440e581ca04024d6c0b904ba0bd24d5c44b1353239c4ca49a7840626524d2c4af01ed03ce07688e7084603cc2204999869e2662480c0b112010ffe1ff840e87e70fcc20f406d841a03e2035c06d00d5264e02d820d132510561ad8414934723a411849a18402080c34d499f88962526473815a8ccf199c054860280d701ac00a48c38c961fcc04f86b4880f101c228419d82b608344a440f382da067407943c5878a0dfa44fc8c3111e04e444f499d90de21b409c887280fb00dc03e499b840207fc3bd499980b603e24cbc0a901e500a60148128932b01741a680f880fb017c160807c92870b044a14993869203e24c8c8e7131f) (ReplayFast.packedGroup 6 0x8cc17c8378846724940f9803b0a8208cc270426585ce2612121c35106e507ce1bc82f904860c34146855704ca13a411981f2829b0534253428d8792289a132c355062e0254122808e8487090c18b891d047200ec26284d9038a094c1e688a884870f441a7828d05f2090c132428d81da0be411c823f047a0ce413cc44504cf11ac16b4265862e133a121c233061a152a119c34902d6240c4fb41f3862e134a0f8c14d08f20baa0d9c23b047a0b0415b419d869205ac23f841306fe07f44be4175847205820b5c23f0476027c175416185ba0c7c170413382660c84493414d847a08fc201414b8e4e0fac38f4147812602d2047c08f066504ce10782c507b9042e19b84b0821307e425d400989560022083c1f103e5034618b8a1080130f9c1ab80c6800f001c00440cb800e0f0a05ec007094902d600380b48177001c05d4085800e099a040c007048501ae003806a80f3001c1194075800e053201ec00702d500be00380bc8047001c0b04015800e0052010c3a9033900360fb84ba800f15640438559030a060401784ef00ee042c0038109001a01e427c802100ea135401e806310da20fc438887310de0e9c00b802305860e0a010c02100f315640c28187005e13c40c084ef09da00ec26a89591292105a01ec559030a060401784ef09da067426a40218ab206140c0802f09de061c278891309fe0084308402f8ab214f4042802e80770d541bb402f8216042444f83df05622672013c1f70c1d008627c83eb09fd006611a88e7069e006407b401f84020f1442b4019926e2612008c255116e2334008827911890046466813306f609540408027052e0a4c46288b7109a006409988cd003e21d40178011004622941ca80208023009c12a808105260a5c426803b115a22dc46680d110f60bbc00c8133118a007c43a803d019e0044004403b804e09540408293116e213400c81330196041c25081b300f200ea083c255020e22dc0998399119904e646a80948043008413282ef10f5020646888c50102051a099c133109a009c46888cd04aa0a340ba4027804e2134099813904aa22dc013884d0032233425081b3118a007c420413984aa22dc466838107160e6c46088cd071a0ab2099c8cd0266051408b88968197008c01088a5019621ea083c3891199009e08388c1004e22940a582ae820f0ab4013c107119a04e412a88b707022344013808110e92106506887480f3283403c438987122342157c2af11890ab613188a4851b0a3415688c082eb0a3c4628175114a04e4083c107112d05d61ca88d102ea051e158887481a3051c068471183762462251c3430945012e47d804a864f080419343c183a20f02333c21912ad15462a8836a8c27252424746118752234a307c203132224c22acc00d00a9151e0db818b13c112ee10283eb12f10f7e08581091146225409c88ca82830bec0a043538976114c48b41af86a62542087c2fb121103261a083de818b0c1c134406d868601b2008c10b000e004408780c5035e032229ec10b021204de5058841114204dc44942b987660ae211bc3b3046d14ce1a4809f07711276076834d05321272298c2030ccd08de0c589d88123070c1154051857e15fa015c21706aa00ac5018987046e0144048412d825a03da292c203134601b2290c995058a26c228ec3370596281a275c09f06060502034c22100d203f2184c3390611102618b8932853f0a7c222410593a2102408244df86060daa257c33d04d10f0e1e18160894b280c0048986890b0fac117437192b60dc44be445585f60b441b4844988920b6a1f4c45b03510f761d4846c878b28a4225435786ae0f8a197c3d1065d0ee6101854701ed0dfe1a983e886e311bc206413f8702008c09f89150949012e1aa845502020026025800885e300bc1304079918a21d403c884c84d30cd41b54165868605941b44245809e0912004c00911d502ee00480ba84cf002448042438012279a035c00900d508ce00483c4829b00240a6416b801225b205ec00901790586004837e802b002400a414386ae0ee41f14073836e2632013c16b004e01ca082c2c5046503a60888160816b00242424043808602d438983030e2102d618382ff0e29010e307861305f61842007c8531012203417f8654801328b400482f1001d004e46d84af02b5003e00981430086123c1348a2d0012003c13383eb016a13ac29983350a620db2021c2430026003c516800904ce08d417983ab11ce010c1b88097020603a200dc105070a006c49e404384d202d402184de81c303841e74269802609a451680b506260d7447b4267945a02d400988f7008614f4134831306b902d6516800900260bc405a80e98012156400980e91435003e007804304ce1472021ca1b0086004a133c00f0a4a099c13482f9145e002419a852111ba0b1c15282e107b711bc22e42b3868e0f44168833506ce123c11a847707ba0f6c17481e5056528be18b8012945b24e40094a2b891e28a611a88da92770d041028908845f07dc11748ff91ce08d41b888ff127508be0e2822e944f0d4c1f142ad855a2312072c0e5137127ce04e89f289630d042584a2592c20da2511c21112f9285e50b8898812302440fa455986820cf42ac41ef81da0f4410881ee944308641f24927841e0ea402f8926943f087408048dd91ba1472445c3eb1115))) (q (ReplayFast.packedGroup 6 0x1c443b414d8bde053400985b082d708441e880ed11ce08d40cf8440829b17bc0bf85db042217040fb8231089a10642d085c102fa03a42c840ff866e150a003c175000e153c11c823f047a15140ce82a907b60b7a07ec1c50a6102ee05d80fc800f001c12a823911720d94458406792ce024c033402f86b2019c01780fe820306140eb400782d604040a68007036613940ef854083670534003810102d60d041e882390a9609540f8883b106e0fac1e689b90a4d001e0f2816b020206cc00381f3098a138c1a083d1047208fc19a84d905ae07c423a81dd03d610d40cc81c70306135a0f9c1df01da0d041e881f10a7d077e076834107a208e411f823d066e111422c82a8836705ac08081df0202147c15f81b30a4507960a681e502d604040f9834107a208e4133852303e20c4c12a883684cf05340f281f304a3074c11941f38a4e07340c1850d0a2e14044a284f483cb05ac08081df87d60d040a6825107d60d041e881f30a1606740f281df09c606dc061851483e708e411f81f284a308e411f854b03e70cd450a8268820305340ba85550202094426881750a1e07140f9852a84a3040411dc1b50467008c18983bd079d07ce0ba818309f6071c28741018472095445483cd1165001e1ac826b042e001c080402f80a600ba0b5c14d02d615240b581430a8106ce19b8239047a0a8411c823f051905ae0ba8239047e08f40ce816b05ae11c422f82a1057e15540a1855a82d7152c0a18552829b05d40a6816b098606740ba8545047e08ec0f9846508ee0d140d982eb00ae017402f809709ce121c28441f388d605d411c823f05b2153a0b5c14d03e605ac19e8239047e0674119853e83e705340b5833d047208f4165833703e505ae25f82bf055a130205bc319079d02b605680b7016905360b5826700a6024c0ce827904a2138c489806703ce02142a9839f0a2a0f4429183b307d60532128c239047e08ec16c846b08e211dc22f88f905160944270428b812608e448981e705160ecc1288512851708e4128854884f3024c0ba8239047e08ec2a784e705b2244c0f3846b0ab6146423b834707660ba20cec175051606742a7426784ce09e4145c335055d09e613c845908d60a2a155c2bf06d10a2e11c823f047a0b64154853e84f30d24076823f047a111411c823b105620bc419828b04a5099e1a480ed02ea08e411f823d0a9e151412a833905b211ac415844480cf019c13341e792d2079c133c065002908ce16c82c513f9087e4d4848e80d7088403580fc83e308e411f823d066a09e20b5c17502d613440f88335099d07c60ba84d1047608fc0f883ab11f211e40a4823905ae133a0f8c17509a20cf411c823f047608f410f88f908f207c426983d10806095441c421f843e08cc0f884d2846705d4268833d07a208e411f823d099e0b5c235844504aa20ea10fc17509a208e40f884d307d60f642658187099a095425e82cb11c107c60ba84d1067a08fc11d8913098a0f9410f82330991079e033896283cb08fc11e80ed092d053619e823f047623e40a683ef03ca12d20efc23f047a0dac0f3848f03be0774222416b85c6099c19e81f102d6027c15d8523012e08fc11e84e305560bdc2a983d107d60abc24b41e7847e08f42a881e503ce125a15dc097013e138c10b8a0d01f907c615d8267067a08e412a882b105207c41b188b0857705ac133823b047e0cf417583ef09260dac157c3370a7d099e0b581750a9d05ae0b5826706720aba133c2e30556099a157c2af02ea1512157c16b055e0b8c15542af866a099e11c823f055e099a155c175047208ec418882d055620a20f9c4f7054505ae0b581f285570a2c18d41f3847208fc0f9833505560b64238845f0a9208e411e82a885570cd419e8239047e244c16b814909220da415f84e083e705d42ad891309cd05ae0ba823f047a03b41a4809f02d611fc1f7841301ee079c2408335033b0ce42a24175833a05d40f982ef05561524156c239047e08f4156419d82ea0bbc48e82f9033a0bf4499853a833b05d449289330aad05d60ba834f05b905d616e830d05de0ce41a3819d047608f405e817f02ea1384282846b00c60ea423282ba861b0bbc19c891d05fa14ba16ec3d1033a0bbc49282dd061a0ce42a0430d924a067405e84e501da07cc11c823f047a111c22f82a30a8107ce186837706aa0de417c82ef06720c74492823902c211ac23b854109c205ac0f9430d924a2474186853505560d3c29d42ab85560672186c47d061a0af42a4430d861a0d3e1bb835506760de417c819d05de08e411f823b039e0b642358477055e0ba407683b309b50c3649282bd0a8107ce49c84cc833b07cc0ce893909950abe11f823d07a20d1c222419d85de24940f98527123a146c17e8239047e067423c814905b20ce428f419d924a07cc293819d0a5a0d1c177891d0a360bf411f823b02d60bac26e809701420d54157419d83e6067426e8225844a012a0cec2ef124a07cc293891d0a360bf40ce42ef83e60bbc291414d847e08ec0a642ef85de0aac2a942ef83e6148c05e84e312720bbc267809f04220b741bc81cf05f205ac28a847f087e08dc28542ef924a152a16ec925068e0d3c05e84e4855f287c28842ad86720a4e151828d87b60b620f8c23f047607c20f9c93903e508ce054893112060baa0f9c1f3099a) (q (ReplayFast.packedGroup 6 0x3da125c3eb0cca068c07b83050cb60be433181b382b6018c20783f104ea095c09e41678d9e181419b86d5060e026c100849b08a6034c35540f7868613f2069c1c503ee08aa04dc33f06d10266174809901360d0c06988550ffe0c1c27e40d385d2026404d81430262201419b834302b6239c247885106d1026e17480990d760cdc0a1895d0d7a0c1c1b4849109260524202824d0d720954011830f04b60ef417a8295012e034a04cc5fd0c9e050c098865680e30264038809b0bc603dc101834306da126c229822f10ae1c6a07bc203068618ac19b836d091e126c473845301ee025c31281f7044625bc31381b503860cc430481230045026e04c807102860ba434a85f70d3a0cdc102834106da126c229822f0d1d0266038862905d21a4c0a18789042225743c0833706da123c47380f70132026c248814908b624bc236838f04d6140c3c1830705b60b4c19b80610746000449a407182860ba403881a3002607ca038c1b300e2050c174826f02ce1b54183836f0936114c17e868c8367050c174824b0365093635e824905c1092e19b86bb002620120d9c14303660ba44ae861306d90006126824b000106ce174814312ba0db4247823511b61b0a038c14305d201c40d98337069e17fa0d9c26f0bfe06cc302434f8026198a038c14305d201c21a6c64f121e1f5218ec15b0d590abe10682ae86370cdc19a865c861b07e44d9430b86d225844e042fd8402215a177c1f9122d0ba6017813885bb06a416cc46308422552139c27311b501c632786290bfa01c432b402f86b20914047802e85af07ec0b142bb857e175a09fc281027d0a3e105828e835b0ea42d441ab806606b40d582f4851f083c2d44177867e24b209ec255051d04d60bb8135027a26d209ac893026a2282144c343048e01b213ec28904fa217215bc43509350abe031826a855b1f5c3ea82490fa50a8e02e805f0d250a860ff82010b510a362e482c70b950a2e10281ff0d6d09d619f8299057e0ada137c06313dd038618980e1020501ee165807a84db09d4145826d04dd0a2e45f8281109109d645788b504ea211a13cc15b0b55076e03181da84d70d0c4f6423f920e150a11ec205090908e618583071031088e0fb8072802b02e400a41a3866a068a10fc343043e0db20f9c335066e1b220f8c3111359068e19b881c815f046c0d14015815e00520eec25d0521072e15f85e680e30834031807080f70d0c1fa806c809f006c09c809300f613cc16a8055009e24e40e5410d848a072a03cc07904450016002809481fb01d451040e58cd2023618388248017002c046810c80f705e400dc23900f600ec015847d127207c400d865f03ca180200dc01b01ca077407e81e50f81077600d81f303ba1cc2072c6cb0d121a9c36882990582071419c80e5054d07c60f88668847301ec01588010076201c35f83391286017422c88e7132a25dc0fe837f101d07c600d82390f9e077647381f7038a263a0a8c1bf038a1eaa025c221009501ee03d880d0056207c3e681dd0f421d7c41183391286118c210815083bb0b04100805f03ba209c48986d7069a28720eec9db0ebd054607481dc80f708fc015826b07d601ec0a8819f0036148436c4151858a08f410b815103e20d0c50e41f18d961a640f883f312b1054610b87610e461a2439883bb02b607dc4c8873a823f0cdc182824906d20964152407b8056244c4108761059607e401187cf0352118c2008421138201ec0b180e90f46015c0a887170442047a135c02b100209ac35f81a908b2239c4e88843101e0eec3ec426b900200ac3a382cb1226203c4b5826b123601544b4804d13b606443c2822103e909ae403833710a60da4248845b029226fa134c2030a41099e19a8337103508fe01582c5118d035e1f48490806f00dc0e380d6844b0924151419d840a0672000c001044908f602e805f0d310796160805d03c906964cc840f07e206920f9c1f30d1108e64ca86d88037081410186d8800f001c00d4225800e0df2000c0070001085e10182010d3107ce4e8876083e3270434c41eb82b61e120f2c3ff12ed07760be8714833b08043d1414d834a119c46d4133858a04ca05ec2c5021101c61d482bf125500ae015847d0bde00ac2d080710bb600ec2c18021017a16c2072c1f908c6114c11540bd8b8208142d081f902fa16440e1811104561134216819a80e3073c01589390ada173c01580bd02fe160c06380710b62027403188688057168401585ef1226160c07285db040607e41dd85c10b9e01d40db8223135e16c2072c02b0bde17b4489858306860392015c02b0bda0fac2ed814d0b0605e647e891b01160e7a0a6c5ed00560fac2ed819d0bda1794098c341057e0a640ad8063075223ba072c1dd0306160c2c881310b62083407285a0826307742c184f30ada088c1dd85c10756173c098890e81cb056c0318153081e10940b683bb0236173a015c14d0b0605e42f6802b044a17ba015c14d0b0605e42f6804b044216c401585db003e1682015c355042e00ac072837482f305342c189130bde05e419a85e882f305e42ed85a103f2179415f84ba82f305342c181790b22045c2d089e30b81077e15f890a83bb0d6c48241b3857e059e1d4888a829b16840b385db029a067c19385b0833f01d4111416782ce06760bf85b082cf03c40b3806302eb) (ReplayFast.packedGroup 6 0x10fc23a4037813e288c10881510f7e00dc3d44151881a10ec205814912b603143f2410187d6002c00f807080f301e4005801f104207ac248814912b6207203cc079040a0d0400583510a6e002c00f881b060e24ea03cc00b003e01c40f5848f092208d40a4846900f2092c3ea4079803e002c03881cf12b61ffa038c04f030e2002005c00b003e01c448983bb033e01d41f1833b00f20afc1818337109501e6114804f02a201e415582f902020f3a03cc48f0936239c22982a301820dd2038c07900e2002c1f58337003e090419e83031179090619b804f0f9e209418e8307067e0afc3fa836900fb0adc2a3407180f2002c1f58337003e27ec12082bf06060da4038849100fa1b52120c04f0ec21f3c0e281810f460304433844c841b23a4060c1f9048102be168828b05b501f60a4895a806f0ecc4de400b806e244c00540378016067c00f82d3006e006c181833d066e072c1b4848f092a239c1fe807d0d2627042be407d818209e201bc17f00160b4c03e801f009e0c0c19e8337041a0eec18681830606123c2498437080a02bc195868f006e19b2195c33704e902be2bd85790aee15cc0c580ae841b01f400f804f066e0eec15f8303067a0da40b2848f041a239c4eb858c80fb007c027817f013e0284181833d066e060c1dd86910cde15ec15f8a2500f90c36174836885a7007c0058187061a0eec0c0818705a60c0c19e833706561a843568693057e062c1b4848f086e02bc0c2867086570c0c19b82bf13e20592186c6bf0776031c3ec809d057e21e2169c0a1013e1ab2046c2bf09f9002e09c832b011a092c19b801f012a214c0458069001607f419882d3101e0c344054331866e1edc18687b485a70f4419b82d30352116422e843708de03141b942d38e8e1f64403878503f606ec169432b811a04e418ec21d03020d8a186c95b05170a2c238408d8272007c125830d066e060418e808d10161e241068370863b1af434086a10d2607ec4ad815308e210740c283310ce10c3640786bf03020d82169c18b02a60caa155c337055508be4aa8788811b0c0c19b809f04220b4a03cc01f011a01e4489822e85471a244bf873a845f070419b82a303d6123c47389f700460eec1db83e503fa08bc34f830d0cf90a8e0cf8217045e1cc417e876c83d70cf426f41c1867e0d6207fc0770271030615180c080f30234489807906f6023419b833d06060dac2498405091e239c1dd819f063a0d5c0e0407986f6023400f86bf06860cdc15f80ff06ee123c03c88e703d50dee07e808c86af028406a40af840e02ba157c2bf055d0c7618e877283831a841ab8766833b0d0c30980fe811b0df40e0808d003e08a403b801b059625ec24d845313160dec0ce81c502fa1bb21bec1c1003e08a4046807700360b2c4bd849b08a60dec1be419d8382007c114808d00ee006c16588d712f5023600f81c106f60cdc046833d06060dac24d8453033a0dfc2da85c5117605f42ca437f83020df60ce8771038a07620cec20105fa08bc39a408d80561d843e7833f038a06040fc8337033a02342a8437b83820dec085849b08a608f400f822900ee006c19b82cb02120364397437b8382007c1bd837d066e0c0c4c08491029224ec0fc895b0e5d0df61bd802b06fa0c1c3e3437d866e260424d84530e620bf40c0876c86f70d0411e835988a2120c07f41e983ee065e0888196832b07a40ca41c186b204e2057c1c1015d0dde35f89f30fb10dd63bc890f0d310d9615f827286b70afc0b3c3b302cd0d660c08337003e061c4b5835906b60c0c1b5848f092208d40a4836512b6202a1b2c33708d20d941b9c95b0fad0d9610e8363801602521adc35f001e203c3c2820f066e283c42f435992d60cdc1ac836306060d6c1b58a2b0d250d8e35f836182621e121adc21109d50d663618789101e0d5e10684ea869f07141a74355840a080c367435183f207dc396401f803e04e21a7c1bf0f510cc6088815e836706cc0e540d583760352187c97309210ace15985468617161c1f5857c861316641f585a485d30b2c02842e188c210ca00fc181003d0b4e15f816481330d0c04c42bb840e046c44d42b388620a2e22f81a884eb0b2c19f830a84e3253c0d4426f8c361cdc3a880990e59093616382cb0b35007e00f824b830e04e211cc63302b618120e5c2c5057506ae19e81ca806306ac0184177857e05da105c2fb095d031610580c4846f080c14541cb866a1152096c2030259059e17d82b281ef0d0447f40d9860627fa062c0a1046d01c61a4888c803f036403880f702ce007c1b0836507d60b0c32c88170a720f1c36287df14021ef200fc0d900e203dc0b382c3067e19643c5801f0d8a056c473848f018a204a00fc78b0a72205c00f874c83670fac0b9c2c5039505be15f82c30ff105b60b782b102d9059e03880d905861fe407bc30f004609544af40d9857e01c204cc307140101c603880f707d6026417481430d3a1e643198343066e1e7c18383690922124c22d8149080a008c12a8771061207143c880d9061e096c13840f781320ba43c086290d260d0c19b80f70f1208443c1830702ca0da404b809d09221dcc22d814900460c243bf830f04b605ca07bc3c70ee6082404e8165060e1e0a04cc07105d202641f5814302ce03dc1f5824b04720c1c40e82f9036503de0a181670346)))) (q (q (ReplayFast.packedGroup 6 0xdc32086390c7a0fac18e863b06b618d20dec7950f3609243c6416d82a608040de811b05de112c2288423090605b41b341c9922600da0e3c48306d1069e0de81a481ab03542d380d50b2e244c2e283eb064d035606a871b12261dc43b485e30596042206ac0d50452069c1f581990036244c3e287cb037f0b2c0d541a7918e0b2c193872c8333246c4b3412b8906026a06ac09901aa0fac489864081ab159431282010452007c31c801b066e0b2c19e890b03f2185a04dc2c50135034e0c58207053a10e2062c0a910b224a204ac095017f02fc13e809c817f09dc141828510c102562a68862811f00fc18881dc80970ea4025406183221262004c009030e023c3a480cf00c21d52047c08f0129028647682ba812b00240c387b9019e01843e1408f830e025404780950012061c06780610fd2061c0c081a7017d02560448008811f1f6c0c38185005f251437d4009830e034c01080090e921ccc39e87550eb607dc0e2818b06720664215843311ce11cc4ad875f005e050c345812b0ec500260c0802101a60024489802f012a0914047833b01421ee43b787c30f92071c3e640a1818a1f6c408880d014206fa062c1fb01aa07242a3842b019610dc06287a083931dec3f787e90fe6071e4ac83390326256a06ac1fb01aa1e92004c0d30012057e1138362801301d40a18009093e061404181d70696220444182b110d5034e0c3818101a61d243dc81850df604443c38655038e054c0fd894702bd034e0c2831d0042034c0e481c50dd5034e1dd88c303d21ccc392868b133e034a0f4c1f90456113420c895910ce1dba0f2c6eb03161bba0dfc3b3018a10f423d84a9101102ee3d287f702361c6204fc21d0175012e4f28467009501860c08061013e1dec05fc7250ede06144a286e480c3008404f80bf00c106ee15d88ed13c9018639987ad00c21f440c286eb12b20ea420b8423057502fe04f802100c206ec39e81b703161d8c0c2848b03221b7c0fa83a9044e02fc033875e8377027c0d3c1f7037606140658547033604443774151891612b2093c1f701ab03543fb40cb82a610c420e8162815b024c0f3409f8042022605681470046074401e812680c30eec0df872503f21dec283899b12261a6c3ce89df0ede051c19c818b0532066400e842b0862117c04f82a90f1e018406587a080c310dc4738299067203b4054892905a205440d3806101120f4c1ea83b5000106fe1dd81e50e7a244c345875b0e66051c0fb818b036e018c0cc842b0862239c22f8929013e06fa0f2c3bb122606ec4ac84170836239c21781e50d521eb4031892902861f320f2c1f90a8e066c08881850ddd06fe3af874f0197032c0f841bb830a0d2a0d7c3d105a2110c4f241a5840a23ca0d1c1d1015a03aa090c1d5008204840a740f391ce03ca02ec05f00ba17da0b0c3db02c1065e0c08628832711cc20f4151868a254a04fc33905320af4112404b868a0a6415e82b48043092c04f80210096186c0be860d0c9e06bc331820501d218e2025c1510302159c0d78657009607942fe41518302054430b81f7035e188c1028561009617d40be89c70c0d05460c08151009605f410281930bf203a42f9419383ca08140fc8565032608ac0e1817d0abd064e0fc844d083210b40be855f0386065a0a8c1af0c82012c302820301d205f430a40e981d2070c20c89828203062c15c4021813e0404010864f0c5611f4331856902a200ec2ff41518c3607e40a9899903de102c47384190896273c06081930c71008623e80210ac618cc0f2803b0bed008623e80210c32195c4ed8566804300ec23e80210c4617d40d28560804311f40a9802102a21044302415192b2105c47389990471008623e857100421572080c09f04aa24741bc892502320f340028261030a248413688450c15027e125809e818f0ce44a1409f813e060409c409f8c621954330809f018e192c310863f01b307e406ac1b703160304226842d0331031e1dd866b0c420c744ed856e813f1954301809f0c96188431f815b036e083204fc603077619ac0108620813b237c472827f10c9026600580370776244c00f80c701b2027c181833f033e040404c86a30f661cb43b4809d037e083204cc00b018e00dc489833f0776007c06c8303013e04040cf81bb01321aec34a86850182101c06a40998016031c01b8913067e0eec00f80d90606027c08081bb033e0274137809911ce1ffc3c9844b018104063ea86af069e0ee206cc9130d961f9c3e080991035031e07e8036813b27dc1a6407180e200dc005801f013a013c48980c701b1027601b891300e2002c00f80c7030e0274181809f110e0f34442834f0d761f5442a8996813b1f9c3e081bb0fce1b2c3e08801013a0d0c0fb812c81b321f404fc0a1013e1aba038c3bb006f01c40d1803680e300dc19a800b003e01c4133824b0f7e215411e83eb08a21c4424187e512f60c7403cc2c50b1501c601b8335063e002c00f87bf04ce07cc181809f1446084417688e70766112c3f2823d039e215201bc03700161d5c00f8821049620143e2881d038a256c2388475083a114c21a81e901821c3c0be8798806f01e41f5800b003e00dc038824b0f661ffc4ad80d908d610dc06287d5063a072a01bc07907d6002c0808303006e073c35d87ff04220dc201bc0370d461b24357895b018a) (q (ReplayFast.packedGroup 6 0x50c0f9857f017a1b3a039c0690d4602040a3803f017207e418980eb036a07540e886750d5e04440c588ab00e50206040814d016a021400d8255033e22e419381bd063205b2042c337023202ac0cf80f902260abc042411391320444193817681f30cdc16882fb0892082a055c337033e02aa05ac081029a02d400d87c102322264088870b064e05ec3ca40b584060d0c0fc8255023202d401c819f0462009c22588e7022603e42c5805b0bc5044e48482fb07761f9201cc0cf00ee22e444c8147022a044c088801d007e213c01c83f708ae0474127827b035502d63df833505f6076c0cf8030810301a40f9814d010202d40b986a6816b0cf403481f303260ba40fc836d121612440f180b4832704640348899064e06040c2866d022200c2040c6a30d961b24105849b08a6088c04041738d960afc14c82a708ba10bc2a383bb0d6505b60a3803f052d02b60fc82fd015a247a0acc3d101da123410540ad815a112a0a6c06906be042604980ef86ba09144db40df83f20cfc162810912161aac0ff83bb0d3d036e0dc894a81930cdc03d4041808227a2058c78b0026205a056c8e7046a09944e540ab855e00c2050c1b7047102061dd86ae80d723f43ea4069922601a448d8967009e25a4040805700d623f405680a1015605340778750815702ac3c140a18b3e02842d740ad8eba1e7c3f880d9101502ae0fb81a502661dda050c5d901b21732040c06900fb0884040809300aa0564256406b80d601a448d8967009e028416282d105f60d0419a807c80d701a448d8967009e25a403580a105a20bec19a81a7051e11a40d680c880d701a44b2804f05a20bec0508341066a095404082db00d611ac0a4809701be036c11a847709220bac1b382570522091a035c09300d5028603480a10332013a050c06905a20bec19e833502e601f6224836680d301f40558069030e1d12034c07d015601a405688fd10161f5c1d480a103b901a603481870f0502ae03e80ad00d2019c19f80ab0162061c3a340b1866a0bec05888fd0e960d943a140ab80fa02ac0c980ad00d2019c47e880f0fb2283c050816c832701a403381870f0902ae19a807d015a0cfc17d80ab032623f43ee83650fa9064e16882fb066a0cfc47e819308d2069e259814905b5064e40282bf01ae0d9a055c07d015a01a405588fd0ee502ae03e8069030e1e241ad878080fb02b4034805700ce07dc03e80ab0eba1d640d28738815701a403380ab03c21e6a055c0ad00d2015c055815300d202b402b81f701b2064c3f840ab83ee1e7c0d2877680fb01a402b81f7015a019c055807d0ec21c8c39d88db036e0d4a03ec335015a01a417d80b1067e02b40d3806900fa015a0d3c73f06ca1cda03ec1f700fa1d5c0d381850db901f615f807d06cd02c6393872106b61c72055c0ab016207860a98069015a015c0fb806701b21fd40c9c8db096602d620c8162816301a402b8067015a01a43bc81b703c102ae17d82d101560cd416d819312b102ae19f82d105f60cd4056806900ae09540a3803f05b6272423a8149086a12442a3836705861dd2034c069016202ac05a410f866a043a0d2c1b7034905060a087d684ef24c447482fc828308244d280a90282202a137c74505f61d1a133c0010549098640082fb0ffd0946082874a84970eec346421f858a087a11cc0a9025904be1fc8239025d01e61b780791425091e0b982c508d20a32120c66907d6194a072c60507d617f206ac0d501c908f610182090c8508e61c982f4844b0bec32e405d80ba248a10ec11f0bc1083e1a1815b0586091a050c20f014203220f7c20f075207ba106c0710cbd07ae16c82a682e3004c32b403180ae1a3c1a180310ece08343b681870b4e05c43b4833705960da417d876a82e300c43b381eb041a1db402b81710d1d08360f5803104a21d9a018c03100ae1a3c10183eb0ee20eec3b585e30ed21d9415f81430eda06ee17d806581520592018c0650eda00c43b380570d1e07ac3b5820b02e3123c4738931039a1d92032c0310ece199c3b8876b066a019402b81050d1d00c638d81f900ae1a3c0f581190376169c3b585e3028e00fc01881710ed900c618980b901d607540188a170dc106ee0fc80570d1e14743b44177830a1b8a0b8c2fb123d047e163811e818716ac1f585b4810b28142d74065830e169a02bc08500ae087447e876680af030c112806500ad030e1128187010a18dc00587b280af08940c380850e52021410687bb044a1ecc06187b706820afc14c83a902a6083c0c281710dd2015c4b481ba81870894042896700ae0ea40bb8429018506ee0dd87a68187030c3d382bb030a1ba2112c21d010a089447e85b8844b087447e808512261ca43dd89db0f650876489820d810a092c106402d805a258a106c0370c6d07be0a9833f00be0b144788171084e0c8409541dd830a1bda0b6c1850df1059e17d83010ff5035618182fb0cc902160b680d503ba059c3b8806585ee1224032808482cf0fac0b6876903ba0354033876d057e02243b581670ec907ae04c862482db244c0b683eb0f8a1cd40f4c959122206a20b6c1dd01aa019c19f81e90f8a1f3c04483370f961cd43d7818505f605b437641e9867e236c25984b90832052424181e9066e0afc1b389590e620bec39741e98f821efc19a82fb11e9077648980d5003e) (ReplayFast.packedGroup 6 0x1f8c39f8111058e014a009c01105c60d7c08488550302004c3c0878303520bec168893e8027024c0f3818100ae051c01f8255002206144e4816702de004c03582ad0fae0584152401390aa0054009874b128a1bf200ac743128a1bd2009c167015e012c3fd401183020cf400883bb0072005411e8013010201ec31d80750c71020602080810c4e06ec316407b877600e4013833d0c8a01d4323401380720b8c020835f001e190c0098064802b244c008803903020eec2fc85fd0bea17dc06c85fa802309540c08147007e004400a407585f601da008c3bb00ea27240428011011a24c4013840b00f600c420c81ab12b21cba046c08d057e023c0d58776811f0cf414c82bf00ee018c17282e701e902363f287df058606aa042c85502ce0234042820f0f61023619e87810efe047c3c1408582ce2154042808d041e1d02046c1fb05b902160b780650fa900560c0891307760614042801500621a8c0f4867c802b023400a8691128a19b2046c685056619fa043c2e10a8d005605e81f70196151c00a819a810b1a8434086ad128a19c2041c3b707c90196104806480ef0cdc0464013857e00e43274005830e000c0038013032e000c00380130c9e0674002401380ee067c00940778006001400f8007010618bc0ce80768107000c0098005000e0eec04180310c2e09dc31a40838006001400983bb0686001c0fb808301421912041c005068607dc0508013000e000c1dd819d0c4d004e0c080050006001c04180050006001c00981710c51004e0028003003e001c04280130c5d02160018005000e0214009862a810b00141a18003000e0cdc04280ad02b21872042c337000a0d0c001800702b218b2041c663033a18ca002c187000600140038083030217da041c0050006001c00f86010bfe0cdc2fc85fd03ee080419e81de800b06044898003000e001403f40538232223a002c003000e01040c08185003e0d7c08c808300a6021c002809f0252075c09d833f010a010c30482730c29021600382bf0c56193c32280d90c35020615f862a80ff015c2fc407b857e0b0c3de4079831606e410480c480ef007c1064073819e0722038c2f9017d010618d80208073033c04c403780621dba01ac0cf006d001e06780708007001c001801d83a602dc18c8023072204f200bc17f0061001e00b8003019e094c4a681cf042a060c4e68129008a001a00bc18700050056088866e800f22e442788cf027e229a001c00300d2001c3408743066e00542cc807b0e3e067c1284007800e0cdc0018015002e006c12a802304660cfc0a181d503a2006400e82c7023e0db43da86f70fae1244216800c803b17543e987fd0f621bcc00682b7021500661de831304b6038414a4017802a001c19b800300d20cf400b80f90bb20b2c03d836d0f06123c0cf880b0032050200bc3370afa1af4187820a802b046403b8255028e007401f8023109e226445c8387002e0e144678281028a0fea003c06900061aec00385d7002a1f5442a8035078e041440240358006200403486bb0bae21543ff8261041627ac2478781033e201400cc21100310056003800300d21aec2eb820910aa087a006c1fb0222036a003c0030f6604643ff8053028e00fc0038313002a010407586f500e604443fc83051121001e001825502321ecc01c8800800700340038343000601fc0fb8035066e01e400d802304660ef40da812d12de025c22881030906096c126836c80f301fc0fb8007006a003400180790632020428e859e8103001c1a18035066e03b417d820b05a2123c2488149107a0a7c0d5407983ee0cdc1268a06806b003401a801b00fe07dc08c8079000d00d60018007068601fc0fb800d0b3a1494390819f0eae080c05087370032123c10587508033074401a801880ff003400380030e5a165c19b8a04806b0494011400d800e000c0a3803f001a0c4c05c81a3028603ac0da8073006a01fc0fb808e80ff1cbc042872a806b0d443a887370eae1d3419a83051411003600682bf000e003419b834301ae0db2006c1470232001c101834300060d4439687510ea60cd417d80a10aa21cdc0e181210db9001e19f800300d21a140038575059619f419b836d0936114c111867f001a092a003c06900061a140038689062601a43438053028e021400a803f0d0601cc075400780d219f434381470416021401f849b0d06114c18c8223034619fa001c0070006020419b81f9068608cc0da823f12dd000e04080df014601a40408007015608ec0ec84510906113c1fe80b102860464189805500060f0411b812f016a0b2c03f810b006a285c33d40b18162020206fc1d5046502f60e181b70cdd02d60fc85730222070c116844d083210b40ca815c8163037411940ab866e01a406f85788147001c040819303f2051c01f8053002a0c4c07581b5011f07044b74085866e0b1c1248305010a12441b3832506460a4a042c45b02920ca2039c3cb03e1001e040811900e6001c0fc807984aa0c4c1a1802304660ef40da81d5025a25bc04b84510206120c12d826304be01e402280bf142e1bfa003c313068607e412a8053028e005401f814301d606d40e8812d12de112c0038181011e232408983050161001e11a801d03f21f143d482f301ee05ac0d083b1075e028c12e826302aa055c4448007113901ce040806900e6))) (q (q (ReplayFast.packedGroup 6 0x8140fb8341021d0016059839c8007002c002800300d204e2001c00b000a001c00680170016000c01a85f6802f002c00b8133001a001c01480350c09005e0068007005200d42ae4007802e002c003834301da013c014804100620f441088043009618ac31684c70596042c17d82d1004611b4497826b02ca124424b838707420eb40128059014a116c133404b8016001c02080c9044a27aa021c00b000e01040188211002e013c2b585630aca082c17d8a19092225c42b0816908320b5a018c00b000e00343318633019215c2006c00b000e244c00580050052067c00640298016000a00bc00b0006007a007c00b00090036005805d02e9002e014800d001e005c02b800b07d601f40398640801700a4006801700ae002c007807300fa18da00bc0170016003435583eb0d4100a60cf800d0062003c0068017122615e400581430d4a00a435180610035005e0218269001a005c0058255004600d41a180f1001e0d7c3d986370f6a047c3d888d500f5010e00b800b001a003c2dc83eb0b89005e00b800b001a003c0cf814300620b1400d806d081e0ff4014828905f627043df4029866e0cd43df40178686002c006800f033e050c01885bf0b7a01d400d400b802e03f401a800d001605fc03f400b8016005c00688fd0d4605fc01880fd0d56276c33e400b802e0034007800b11fa15e200bc0fd006a0034014800b003e18e431e82cb066e18ec17d8289002d00a6006817f006200a4007818302320142014c00d001e05fc01881d30b7a03c44a6823303060074109804f0b1216ec2db8093139a046c16380a90252033443f400b801a003c2b2800b0b79004e0ea8123007a01ac0d880e3029d00460fd832c801b00340098011006a018c00f804307d6198c06a80288087007c327885300510036009800d0022003c025807d001e0c2402183eb0eae1a3413889a6808709540118743008600a2025c011001a004c007807d00960954011835f067e01941f5806700ee047c46a807b04d21b1a03bc2690da9019e1aa85210d9d01960088013001a003c03e804b00ce0cfc12a802302320d7c03280770102047c46a817d00f6250437940818d7a09c44e840778d7608442904065801e202c402802911b20bec00c801a8097003c4fc804b0b160954011835f11aa01dc1f5806500f70064077407780ce003c4fc830b06be177c2eb83d1093a047c16785d500320432033c00f0365014e0e8803d131100a619b81a904b2026a009c17f001b00340148011001e004c0a5805307d61e7c01a87990c6606fc00d83c104661df40ea80e90dcd014e008800d002600a400787890682008c12a8783006a1e0431482cb023e1dfc00c81ab0035010e3a2826f060a00643a040138052003c162805f123621c2006c00d002200d4014800f0026007c315862d037e013a009c119001a00a4007801d0306074c4e1801304661b8c0d5804e801b060c00880350052003c08b8051003e01040278053059600340d5861c801b0b2c19e835f03f6054c0b1841b083e10bc241836900860bec0e7800d0c8d014e01a861b0cc6197417d81ee80a323f40e9801d0466004c16689ab009e1c2414481ab0ced00a6008800f00a200d4033805300c6012c48d830912d2259c014801b01b2072c0d54067801e05e2028c011001e27e401a805100c6012c033806b044e23540a8406b83a200f41e74067806a018c007831900ca0fac2eb811f0ba9019610e85e680c7003c2b383eb0ae1014e00780c280a3004401a800f023201442b1855d0ad204c42b8405183a600740c182330026013c2c782cd0355012e00785d907d617aa014c00f0ba60fac2e3401181fa244c014800f0286067c1dd801b10aa072c008804b0afa171c2ec82fb00c900460e588550d261e0c17d80108097072c00d88550096004425182608097215435e80610d7500a64898029001e050c0cf83bb00360cfc150858b009616b42bb85a90b5e0afc0dd404b8542014c2c5802700a2012a029c57b0b9a01d42e5404b83ee06dc013822b0b02012c22840299226003c0a1801b0776067c02985e3005209a43484029804e06dc34b802905f604ac2284053801e050c00d83bb04020b14029852103e61ac4357806185f609d2029c1b70052113c1fe89ba80970bec0e3403f83ee0242014c1f71389004e0e78845005204d2007c1870302003c009801e802b062c0a98111023606e441a83ec802700fc00783c100ce089c030400f801e00fc1af803504820424007803f002600d400a82408027003c01f80350482003c04487b7030a004a01fc181001e00fc1dd8143009600e4324861f0c5e014c0db863c80a7030422588e71226056c300404b8ca6002c400403f807e015c018800f0776050c3e087310f561edc10b86a70352054c03181f901e6116201fc00f077609540a18185028e0cfc01f89c90026012c3f387ed023e1f82025c1f70046020c0fe81b70a8e10b44ba40138e8e1f644a286f880230cf41b4848f11ce24c43ea80770ee5003e0c38181067a0b8c00880350096004c00783eb0c66198c06a80768097004401a81810026039403f800f07d6198c18e82b30c99003e008803500260b8c1af864f066e194400780ae802700440c082e306be004c08480158126015c0f383eb04aa051c01f8185139200543ab870f128a1faa00ac2b30de2) (ReplayFast.packedGroup 5 0x3439e80e90ddd004e000800f85c6086c0118125077e014c0358107072e0c64178400b8006000400587db0e9205f4017400d800604040be834a8017000c00081d10232008c09283bf002601ac0d886fb01c604ea002c001000a000403e80030002067c46186db0016009c3fb400b8006067c3b181190046004c0748718800b000c0cf8810800324e4000803700060004002800b12261f441a385c3002e1f0a005c001000a000c2e187ad0d52081c054834900b603ec20783fd0006170c4e087c2800b073c0018001001a105400283ab0f720804005400d8002000c35485c30f72264c205841912b21cca005c0030b861f441a3805f07520f8425b842511e21cca002c969000a00b4037400180020344001800d001600043ce88fd0f0e1e5c48d833912d2250c043877a801b0004068800b00020034007800300020b8c049891b048a25a416a83330676005400b87e901b21d5200bc0030752276c20882990eb61cf40f68339035d005600181270ec5003e4898000801b244c00188fd1022200c4ed87488017000c000800b01a216ca005c00101a2000c00088fd0bba000c01181190b4600540054001801a000c00780010d36268401181190e4a009c074877b00261b92007c00f001b0004114840909160032007c0030002003c00b89dd000608044c980270816239c20c844b023200fc011801d0026256439e401d8006256436f40178006005c34586cd12b2107c23080c70da5005e00182011326009c20788e707fa112c08c803f0046005c3fb80130e31005e00183bb13821fa2007c00300021614076800f0be20f4401181190b4600542e880a9076606dc06940158452004c0c4400f8006168c1dd800b81b21742000c00b0002060c0e6800f1272000c3728725128a1dea007c1cd0322122c0fa81fd030627340948939000607340c1800f00231a2c35a89450cf1003e00189cd0306045c0e683d101da003c0e9801d008a04ec389870d03ca1b7c382833905920042007c0030b4617442c981fb0029000600583d700020154026800d862e01ac006400180060d1c1e885290d82200c2ee8787101203b4108805b05a20ce402a80490e9207ec0a9890d02c6063c0c684170836239c211844508de03ec478829b05be029c1d28000801b06444fa400b801a07340c8848b03ea08640c189390015003600684090bbe202c402874b05820a6419c81fb054e2444117400d8006200c2ee878710121d241608299067207ec0f5400b800617c436d87a501761c643fb805b00f1001e1e681b0800700e401480ff001e001c0bf8002800f00a4003801f0055001e01485670ad6002c00685710aca)) (q (ReplayFast.packedGroup 3 0x24e40018925030e002401e83bb000e00cc023826d00160f3442286f30e0e1c04381832f0ce5003e1bc8000801b000409c831700d5002601d8001839e002400780010782006a005c7f910261ef4362800b10290016006800300120012007c0090271003600480cf0271002e17f81c50a65000e00180208013000c00440058002013c18982430232000402783130466008c1e0825503aa039c06e89cd003204bc0028003026e1c12002c09500e2001404e827b11c50016143885a800324e40018001000a003c3d6817f0f7201f40be87330d520d2c4ea89d2800b00040bf800300160014000801300fa05f40088003040a) (ReplayFast.packedGroup 1 0x28939027200141bc8001000a00ec1e48a27030e06040af40018002000c49c808a800700340008181001e0c541298185022e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15163 : (runProg 6 (evenMask 217) (s15163,get4 s15163 0) p15163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h16 h39 h62 h78 h80 h88 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u86 := (R u118 (R u88 (R u70 Z1137 70) 88) 118)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u117 := (R u126 (R u120 (R u118 Z2762 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2774 118) 120) 126)
  have u119 := (R u120 (R u118 (R u88 Z2870 88) 118) 120)
  have u116 := (R u120 (R u118 (R u88 Z2879 88) 118) 120)
  have u104 := (R u120 (R u118 (R u88 Z2882 88) 118) 120)
  have u58 := (R u122 Z2946 122)
  have u121 := (R u126 (R u124 (R u122 Z2973 122) 124) 126)
  have u106 := (R u126 (R u124 (R u122 Z2984 122) 124) 126)
  have u90 := (R u126 (R u124 (R u122 Z2985 122) 124) 126)
  have good : Claims4 f s15163 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5719 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u29 Z1555 29),Z3399,Z4931⟩,⟨⟨(R u70 Z380 70),(R Z7345 u104 104),(R u70 Z380 70),(R u70 Z380 70)⟩,Z1834,Z3733,(R Z5211 u86 86)⟩,⟨(R (R Z773 u77 77) u80 80),Z2247,(R Z4347 u86 86),(R Z5375 u106 106)⟩,⟨(R u120 (R u88 Z1237 88) 120),(R u49 Z2525 49),(R Z4777 u106 106),(R Z5533 u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5806 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u93 Z1593 93),Z3534,(R Z4961 u86 86)⟩,⟨⟨Z522,(R (R (R Z7417 u16 16) u80 80) u116 116),Z522,Z522⟩,(R Z1945 u54 54),Z3799,(R Z5236 u90 90)⟩,⟨Z970,(R u45 Z2299 45),(R Z4520 u102 102),(R (R Z5422 u86 86) u102 102)⟩,⟨Z1380,(R u49 Z2693 49),(R Z4807 u86 86),Z5572⟩⟩,⟨⟨⟨Z184,(R (R Z6779 u16 16) u80 80),Z184,Z184⟩,(R u113 (R u65 Z1695 65) 113),Z3589,(R Z4990 u90 90)⟩,⟨⟨Z556,(R (R Z7459 u16 16) u80 80),Z556,Z556⟩,(R u39 Z2034 39),(R Z4023 u106 106),Z5263⟩,⟨Z1003,(R u45 Z2385 45),(R Z4599 u102 102),(R Z5454 u86 86)⟩,⟨Z1421,(R u124 Z3035 124),(R Z4832 u90 90),(R (R Z5619 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u39 Z315 39),(R Z6842 u116 116),(R u39 Z315 39),(R u39 Z315 39)⟩,(R Z1813 u103 103),Z3677,(R Z5024 u102 102)⟩,⟨⟨Z599,(R (R Z7744 u104 104) u119 119),Z599,Z599⟩,(R (R Z2162 u10 10) u58 58),(R Z4219 u102 102),(R Z5327 u90 90)⟩,⟨(R (R (R Z1118 u6 6) u24 24) u54 54),Z2443,(R Z4736 u86 86),(R Z5498 u86 86)⟩,⟨(R u29 Z1473 29),Z3237,Z4867,Z5666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5733 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 Z1565 29),Z3460,Z4938⟩,⟨⟨(R Z429 u10 10),(R (R Z7398 u16 16) u80 80),(R Z429 u10 10),(R Z429 u10 10)⟩,Z1838,Z3739,(R Z5216 u86 86)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2257,Z4403,(R (R Z5383 u102 102) u106 106)⟩,⟨(R u88 (R Z1248 u86 86) 88),(R u49 Z2576 49),(R Z4786 u90 90),Z5541⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6309 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1606,Z3543,Z4968⟩,⟨⟨Z531,(R (R Z7434 u16 16) u80 80),Z531,Z531⟩,(R (R Z1949 u6 6) u54 54),Z3866,(R Z5242 u90 90)⟩,⟨Z983,(R u45 Z2306 45),Z4533,(R (R Z5432 u86 86) u90 90)⟩,⟨Z1389,(R u39 Z2807 39),Z4814,(R (R Z5589 u90 90) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z6784 u16 16) u80 80),Z194,Z194⟩,Z1723,Z3613,Z4996⟩,⟨⟨Z562,(R (R (R Z7473 u16 16) u80 80) u128 128),Z562,Z562⟩,Z2043,Z4075,(R (R Z5278 u102 102) u106 106)⟩,⟨(R u88 Z1020 88),(R u45 Z2395 45),(R Z4619 u102 102),(R Z5459 u86 86)⟩,⟨Z1430,(R u124 (R u122 Z3081 122) 124),Z4839,(R (R Z5633 u90 90) u106 106)⟩⟩,⟨⟨⟨Z334,(R (R Z7053 u16 16) u80 80),Z334,Z334⟩,Z1819,Z3688,Z5046⟩,⟨(R u74 Z606 74),Z2210,Z4251,(R Z5341 u90 90)⟩,⟨Z1164,(R Z2457 u16 16),(R Z4742 u102 102),(R (R Z5512 u90 90) u102 102)⟩,⟨(R u29 Z1477 29),(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z4883 u106 106),(R Z5675 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5746,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u29 Z1569 29),Z3465,Z4946⟩,⟨⟨(R u65 Z446 65),(R (R Z7404 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1866 u104 104),Z3759,Z5223⟩,⟨Z894,Z2277,Z4471,(R Z5397 u106 106)⟩,⟨(R (R Z1304 u90 90) u121 121),(R u113 Z2615 113),Z4793,Z5550⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6321 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1630 u16 16) u24 24),Z3568,Z4974⟩,⟨⟨Z543,(R (R (R Z7445 u16 16) u80 80) u104 104),Z543,Z543⟩,(R u39 Z1987 39),Z3881,(R Z5251 u106 106)⟩,⟨Z988,(R u109 Z2318 109),(R Z4556 u102 102),(R (R Z5437 u86 86) u90 90)⟩,⟨Z1410,Z3017,Z4820,(R Z5598 u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6793,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1737,Z3618,(R Z5005 u106 106)⟩,⟨⟨Z573,(R (R (R Z7484 u16 16) u80 80) u119 119),Z573,Z573⟩,(R u45 Z2084 45),Z4103,(R Z5292 u106 106)⟩,⟨Z1042,(R u109 Z2409 109),(R Z4656 u106 106),(R (R (R Z5474 u86 86) u102 102) u106 106)⟩,⟨(R u124 Z1449 124),(R u45 (R u29 Z3121 29) 45),Z4844,(R Z5646 u90 90)⟩⟩,⟨⟨⟨(R Z350 u103 103),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z350 u103 103),(R Z350 u103 103)⟩,Z1823,Z3712,Z5197⟩,⟨Z724,Z2236,Z4270,Z5362⟩,⟨(R Z1172 u24 24),(R Z2461 u16 16),Z4750,(R Z5520 u90 90)⟩,⟨(R u93 Z1489 93),Z3335,Z4897,(R Z5692 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5773 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1583 93),Z3528,(R Z4955 u86 86)⟩,⟨⟨Z513,(R (R (R Z7410 u16 16) u80 80) u128 128),Z513,Z513⟩,(R u45 (R u39 Z1873 39) 45),Z3763,Z5229⟩,⟨(R (R (R (R Z934 u66 66) u86 86) u90 90) u114 114),(R u124 Z2288 124),Z4495,Z5411⟩,⟨(R (R Z1330 u10 10) u58 58),(R Z2651 u56 56),(R Z4802 u86 86),(R Z5558 u102 102)⟩⟩,⟨⟨⟨Z162,Z6561,Z162,Z162⟩,(R u49 (R u1 Z1669 1) 49),Z3574,(R (R Z4982 u90 90) u102 102)⟩,⟨⟨Z547,(R (R (R Z7452 u16 16) u80 80) u128 128),Z547,Z547⟩,(R u39 Z2001 39),Z3885,Z5258⟩,⟨Z993,(R u45 Z2334 45),Z4572,(R (R Z5447 u86 86) u106 106)⟩,⟨Z1415,(R u124 Z3031 124),(R Z4827 u90 90),(R Z5603 u90 90)⟩⟩,⟨⟨⟨Z302,(R Z6812 u116 116),Z302,Z302⟩,(R u39 Z1770 39),Z3671,(R Z5012 u102 102)⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R Z7516 u116 116),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,(R Z2158 u10 10),(R Z4203 u90 90),Z5302⟩,⟨(R u93 Z1082 93),(R u109 Z2421 109),Z4692,(R (R Z5488 u86 86) u106 106)⟩,⟨(R u29 Z1468 29),Z3216,(R Z4852 u106 106),Z5657⟩⟩,⟨⟨⟨Z360,(R (R (R Z7299 u16 16) u80 80) u104 104),Z360,Z360⟩,Z1830,Z3718,Z5203⟩,⟨(R Z748 u16 16),Z2242,Z4294,Z5367⟩,⟨(R u88 Z1232 88),(R (R (R (R Z2487 u80 80) u104 104) u110 110) u128 128),(R Z4771 u90 90),Z5526⟩,⟨(R u29 Z1502 29),Z3357,(R Z4924 u90 90),(R Z5708 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z5720 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u29 Z1556 29),Z3401,Z4932⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z7349 u119 119),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,Z1835,Z3735,(R Z5212 u86 86)⟩,⟨(R (R Z774 u77 77) u80 80),Z2249,Z4377,Z5376⟩,⟨(R u120 (R u88 Z1245 88) 120),(R u49 Z2526 49),Z4778,(R Z5535 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5838 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u93 Z1594 93),Z3536,(R Z4965 u86 86)⟩,⟨⟨Z524,(R (R (R Z7419 u16 16) u80 80) u119 119),Z524,Z524⟩,(R Z1946 u6 6),Z3800,(R (R Z5238 u90 90) u102 102)⟩,⟨Z971,(R u45 Z2302 45),(R Z4527 u106 106),(R Z5425 u86 86)⟩,⟨Z1381,(R u39 Z2801 39),(R Z4808 u86 86),Z5576⟩⟩,⟨⟨⟨Z185,(R (R Z6780 u16 16) u80 80),Z185,Z185⟩,(R u113 (R u65 Z1701 65) 113),Z3591,Z4991⟩,⟨⟨Z557,(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116),Z557,Z557⟩,(R u39 Z2035 39),Z4031,Z5267⟩,⟨Z1004,(R u45 Z2386 45),(R Z4602 u102 102),(R (R Z5455 u86 86) u102 102)⟩,⟨Z1424,Z3042,(R Z4833 u90 90),(R (R Z5620 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u39 Z320 39),(R Z6856 u104 104),(R u39 Z320 39),(R u39 Z320 39)⟩,(R Z1814 u103 103),Z3679,(R Z5028 u102 102)⟩,⟨⟨Z600,(R Z7748 u116 116),Z600,Z600⟩,Z2189,(R Z4227 u106 106),(R Z5333 u106 106)⟩,⟨(R (R (R Z1119 u6 6) u24 24) u54 54),Z2449,Z4737,(R Z5502 u86 86)⟩,⟨(R u29 Z1474 29),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R Z4869 u102 102) u106 106),Z5671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5737 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1566 29),Z3462,Z4942⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z7400 u16 16) u80 80),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1846,Z3741,(R Z5217 u86 86)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2260,(R (R Z4443 u90 90) u106 106),(R Z5384 u102 102)⟩,⟨(R u29 Z1255 29),(R u49 Z2578 49),Z4789,(R Z5542 u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6311 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1627 u16 16) u24 24),Z3563,(R Z4970 u102 102)⟩,⟨⟨Z539,(R (R (R Z7438 u16 16) u80 80) u116 116),Z539,Z539⟩,(R (R Z1950 u6 6) u54 54),Z3868,(R Z5246 u90 90)⟩,⟨Z984,(R u45 Z2308 45),Z4535,(R (R Z5433 u86 86) u90 90)⟩,⟨Z1394,Z2999,Z4815,(R Z5592 u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1729,Z3614,Z4997⟩,⟨⟨Z563,(R (R (R (R Z7475 u16 16) u80 80) u116 116) u119 119),Z563,Z563⟩,Z2045,Z4079,(R Z5279 u102 102)⟩,⟨(R u88 Z1021 88),(R u45 (R u39 Z2396 39) 45),(R Z4651 u106 106),(R Z5463 u86 86)⟩,⟨Z1444,(R u124 (R u122 Z3082 122) 124),(R Z4840 u102 102),(R (R Z5637 u90 90) u106 106)⟩⟩,⟨⟨⟨Z340,Z7057,Z340,Z340⟩,Z1820,Z3707,Z5050⟩,⟨(R Z616 u80 80),Z2211,Z4252,(R Z5347 u90 90)⟩,⟨Z1167,(R Z2458 u16 16),(R Z4744 u106 106),(R (R Z5514 u90 90) u106 106)⟩,⟨(R u29 Z1478 29),Z3274,(R Z4888 u106 106),(R Z5679 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5754 u102 102) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1580 93),Z3467,Z4947⟩,⟨⟨(R u78 (R u74 Z486 74) 78),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,(R (R Z1867 u104 104) u116 116),Z3760,Z5224⟩,⟨Z900,(R u124 Z2278 124),(R Z4479 u102 102),(R Z5398 u106 106)⟩,⟨Z1309,(R u113 Z2616 113),Z4794,(R (R Z5552 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6323 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1631 u16 16) u24 24),Z3569,Z4978⟩,⟨⟨Z544,(R (R Z7446 u16 16) u80 80),Z544,Z544⟩,(R u39 Z1989 39),Z3882,Z5252⟩,⟨Z989,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R Z4564 u106 106),(R (R Z5438 u86 86) u90 90)⟩,⟨Z1411,Z3018,Z4821,(R (R Z5599 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),Z6795,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,(R (R (R Z1762 u66 66) u106 106) u114 114),Z3619,Z5006⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R (R (R Z7485 u16 16) u80 80) u119 119) u128 128),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,(R u45 Z2089 45),Z4119,(R Z5293 u106 106)⟩,⟨(R u29 Z1044 29),(R u109 Z2411 109),(R Z4671 u106 106),(R (R Z5475 u86 86) u102 102)⟩,⟨(R u124 Z1458 124),(R u45 (R u29 Z3124 29) 45),Z4848,Z5653⟩⟩,⟨⟨⟨(R Z351 u103 103),(R (R (R Z7076 u16 16) u80 80) u116 116),(R Z351 u103 103),(R Z351 u103 103)⟩,Z1824,Z3713,Z5198⟩,⟨(R Z745 u16 16),Z2237,Z4276,Z5363⟩,⟨(R u88 Z1177 88),(R (R (R Z2482 u104 104) u110 110) u128 128),Z4768,Z5521⟩,⟨(R u93 Z1493 93),Z3337,Z4921,Z5693⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5796 u102 102) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1590 93),Z3530,(R (R Z4957 u86 86) u102 102)⟩,⟨⟨Z517,(R (R Z7412 u16 16) u80 80),Z517,Z517⟩,(R u45 Z1879 45),Z3764,Z5230⟩,⟨Z941,(R Z2290 u106 106),Z4515,(R (R Z5418 u86 86) u90 90)⟩,⟨(R (R Z1333 u10 10) u58 58),(R Z2652 u60 60),(R Z4803 u86 86),(R Z5566 u106 106)⟩⟩,⟨⟨⟨Z164,(R Z6565 u128 128),Z164,Z164⟩,(R u49 (R u1 Z1675 1) 49),Z3575,(R (R Z4984 u90 90) u106 106)⟩,⟨⟨Z550,(R (R (R Z7453 u16 16) u80 80) u104 104),Z550,Z550⟩,(R u39 Z2003 39),Z3886,(R Z5259 u102 102)⟩,⟨Z997,Z2382,Z4587,(R Z5448 u86 86)⟩,⟨Z1416,(R u124 Z3032 124),(R Z4828 u90 90),(R Z5607 u90 90)⟩⟩,⟨⟨⟨Z308,(R Z6833 u116 116),Z308,Z308⟩,Z1799,Z3672,Z5020⟩,⟨⟨(R u74 Z593 74),(R Z7582 u116 116),(R u74 Z593 74),(R u74 Z593 74)⟩,(R (R Z2159 u10 10) u58 58),Z4207,Z5306⟩,⟨(R (R Z1091 u86 86) u117 117),(R u109 Z2424 109),Z4707,(R (R Z5489 u86 86) u106 106)⟩,⟨(R u29 Z1470 29),Z3232,Z4853,Z5658⟩⟩,⟨⟨⟨(R (R (R Z377 u6 6) u16 16) u24 24),(R (R Z7305 u16 16) u80 80),(R (R (R Z377 u6 6) u16 16) u24 24),(R (R (R Z377 u6 6) u16 16) u24 24)⟩,Z1831,Z3719,Z5207⟩,⟨Z750,Z2243,Z4295,Z5368⟩,⟨(R u88 Z1233 88),(R u49 Z2490 49),Z4772,Z5527⟩,⟨(R u29 Z1505 29),Z3359,Z4925,(R Z5710 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z5724 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1557 29),Z3434,Z4936⟩,⟨⟨(R u88 Z385 88),(R Z7352 u128 128),(R u88 Z385 88),(R u88 Z385 88)⟩,Z1836,Z3737,(R (R Z5213 u86 86) u102 102)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2253,(R Z4387 u102 102),Z5377⟩,⟨(R u120 (R u88 Z1246 88) 120),(R u49 Z2532 49),Z4779,Z5536⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5842 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u93 Z1595 93),Z3540,(R Z4966 u90 90)⟩,⟨⟨Z525,(R (R Z7421 u16 16) u80 80),Z525,Z525⟩,(R (R Z1947 u6 6) u54 54),Z3830,(R (R Z5240 u90 90) u106 106)⟩,⟨Z980,(R u45 Z2303 45),(R Z4528 u106 106),(R Z5426 u86 86)⟩,⟨Z1382,Z2805,(R Z4812 u86 86),Z5580⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z6782 u16 16) u80 80),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u113 (R u65 Z1704 65) 113),Z3593,(R Z4993 u102 102)⟩,⟨⟨Z560,(R (R (R Z7466 u16 16) u80 80) u104 104),Z560,Z560⟩,(R u39 Z2039 39),Z4055,(R Z5268 u102 102)⟩,⟨Z1005,(R u45 (R u39 Z2393 39) 45),(R Z4603 u102 102),(R (R Z5457 u86 86) u106 106)⟩,⟨Z1425,Z3043,(R Z4837 u90 90),(R (R Z5624 u90 90) u102 102)⟩⟩,⟨⟨⟨Z328,(R (R Z6857 u104 104) u116 116),Z328,Z328⟩,(R Z1817 u103 103),Z3680,(R Z5041 u106 106)⟩,⟨⟨Z601,(R (R Z7797 u104 104) u116 116),Z601,Z601⟩,Z2197,Z4231,Z5335⟩,⟨(R (R (R Z1121 u6 6) u24 24) u54 54),Z2452,(R Z4738 u90 90),(R Z5509 u90 90)⟩,⟨(R u29 Z1475 29),(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z4870 u102 102),(R (R Z5673 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5738,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u29 Z1567 29),Z3463,(R Z4943 u102 102)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z7401 u16 16) u80 80),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1853,Z3756,(R Z5221 u86 86)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u124 Z2274 124),(R Z4447 u90 90),(R Z5385 u102 102)⟩,⟨(R u29 Z1260 29),(R u49 Z2579 49),(R Z4790 u102 102),Z5545⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6313 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1628 u24 24),Z3564,(R Z4972 u106 106)⟩,⟨⟨Z541,(R (R Z7442 u16 16) u80 80),Z541,Z541⟩,(R u39 Z1983 39),Z3875,Z5247⟩,⟨Z985,(R u45 Z2310 45),Z4551,(R (R (R Z5434 u86 86) u90 90) u102 102)⟩,⟨Z1395,Z3011,(R Z4817 u102 102),(R Z5593 u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z6791 u16 16) u80 80),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1730,Z3615,Z5001⟩,⟨⟨Z564,(R (R (R Z7477 u16 16) u80 80) u116 116),Z564,Z564⟩,Z2048,(R Z4087 u102 102),(R Z5280 u102 102)⟩,⟨(R u88 Z1027 88),(R u45 (R u39 Z2397 39) 45),(R Z4652 u106 106),(R (R Z5464 u86 86) u102 102)⟩,⟨Z1445,(R u124 (R u122 Z3094 122) 124),(R Z4842 u106 106),(R Z5638 u90 90)⟩⟩,⟨⟨⟨Z343,(R (R Z7068 u16 16) u80 80),Z343,Z343⟩,Z1821,Z3708,Z5194⟩,⟨(R u45 (R u29 Z634 29) 45),Z2212,(R Z4254 u86 86),(R Z5351 u90 90)⟩,⟨(R Z1169 u24 24),(R Z2459 u16 16),Z4745,(R Z5515 u90 90)⟩,⟨(R u29 Z1480 29),Z3325,Z4889,(R Z5687 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z5755 u102 102),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u93 Z1581 93),Z3498,Z4951⟩,⟨⟨(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106),(R (R (R Z7407 u16 16) u80 80) u119 119),(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106),(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106)⟩,(R Z1868 u116 116),Z3761,(R Z5226 u102 102)⟩,⟨Z901,(R u124 Z2285 124),(R Z4487 u106 106),Z5403⟩,⟨(R Z1328 u10 10),(R u113 Z2617 113),Z4798,(R Z5553 u102 102)⟩⟩,⟨⟨⟨Z141,Z6351,Z141,Z141⟩,(R (R Z1632 u16 16) u24 24),Z3570,(R Z4979 u90 90)⟩,⟨⟨Z545,(R (R (R Z7447 u16 16) u80 80) u116 116),Z545,Z545⟩,(R u39 Z1998 39),Z3883,Z5253⟩,⟨Z991,(R u45 Z2330 45),Z4567,(R (R Z5442 u86 86) u90 90)⟩,⟨Z1413,Z3019,Z4825,(R (R Z5601 u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102),(R Z6800 u116 116),(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102),(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102)⟩,(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),Z3620,Z5007⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z7490,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,(R (R Z2133 u106 106) u121 121),Z4190,(R Z5297 u106 106)⟩,⟨(R u29 Z1050 29),(R u109 Z2412 109),Z4675,(R (R Z5476 u86 86) u102 102)⟩,⟨(R u124 Z1459 124),(R u45 (R u29 Z3125 29) 45),Z4849,(R Z5654 u102 102)⟩⟩,⟨⟨⟨(R Z352 u103 103),(R (R Z7080 u16 16) u80 80),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1828,Z3715,(R Z5199 u102 102)⟩,⟨(R Z746 u16 16),Z2239,Z4291,(R Z5364 u102 102)⟩,⟨(R u88 Z1180 88),(R (R (R Z2484 u80 80) u110 110) u128 128),(R Z4769 u86 86),Z5522⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z3339,(R Z4922 u86 86),Z5697⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z5801 u102 102) u106 106),Z88,Z88⟩,(R u93 Z1591 93),Z3531,(R (R Z4959 u86 86) u106 106)⟩,⟨⟨Z518,(R (R Z7413 u16 16) u80 80),Z518,Z518⟩,(R (R (R Z1920 u102 102) u103 103) u117 117),Z3773,Z5234⟩,⟨Z959,(R u45 Z2297 45),Z4516,(R Z5419 u86 86)⟩,⟨Z1374,(R (R Z2653 u56 56) u60 60),(R (R Z4804 u86 86) u102 102),(R Z5567 u106 106)⟩⟩,⟨⟨⟨Z165,(R Z6651 u128 128),Z165,Z165⟩,(R u49 (R u1 Z1678 1) 49),Z3578,(R Z4985 u90 90)⟩,⟨⟨Z551,(R (R Z7454 u16 16) u80 80),Z551,Z551⟩,(R u39 Z2031 39),Z3975,(R Z5261 u106 106)⟩,⟨Z998,(R u45 Z2383 45),Z4588,(R Z5449 u86 86)⟩,⟨Z1418,(R u124 Z3033 124),(R (R Z4829 u90 90) u102 102),(R (R Z5608 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u39 Z309 39),(R Z6840 u104 104),(R u39 Z309 39),(R u39 Z309 39)⟩,Z1800,Z3674,(R (R Z5022 u102 102) u106 106)⟩,⟨⟨(R u74 Z594 74),(R Z7741 u104 104),(R u74 Z594 74),(R u74 Z594 74)⟩,(R (R Z2160 u10 10) u58 58),Z4211,(R (R Z5318 u86 86) u102 102)⟩,⟨(R (R Z1116 u6 6) u24 24),(R Z2433 u103 103),Z4734,(R (R Z5493 u86 86) u106 106)⟩,⟨(R u29 Z1471 29),Z3234,Z4854,Z5662⟩⟩,⟨⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z7306 u16 16) u80 80) u128 128),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1832,Z3722,(R (R Z5209 u86 86) u90 90)⟩,⟨(R (R Z771 u77 77) u80 80),Z2244,Z4296,Z5372⟩,⟨(R u120 (R u88 Z1234 88) 120),(R u49 Z2505 49),Z4773,Z5531⟩,⟨Z1553,Z3395,Z4926,Z5716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z5732 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u29 Z1564 29),Z3437,(R Z4937 u86 86)⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z7382 u128 128),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,Z1837,Z3738,(R (R Z5215 u86 86) u106 106)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2255,Z4401,Z5381⟩,⟨(R u120 (R u88 Z1247 88) 120),Z2575,Z4783,Z5537⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5856,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1604,Z3542,Z4967⟩,⟨⟨Z530,(R (R (R Z7422 u16 16) u80 80) u128 128),Z530,Z530⟩,(R (R Z1948 u6 6) u54 54),Z3861,(R Z5241 u90 90)⟩,⟨Z982,(R u45 Z2304 45),Z4531,(R Z5430 u86 86)⟩,⟨Z1383,(R u39 Z2806 39),(R Z4813 u90 90),(R Z5587 u90 90)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z6783 u16 16) u80 80),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u113 (R u65 Z1705 65) 113),Z3595,(R Z4995 u106 106)⟩,⟨⟨Z561,(R (R (R (R Z7467 u16 16) u80 80) u104 104) u128 128),Z561,Z561⟩,Z2041,Z4065,Z5276⟩,⟨Z1009,(R u45 Z2394 45),(R Z4604 u102 102),(R Z5458 u86 86)⟩,⟨Z1427,Z3044,Z4838,(R (R Z5632 u90 90) u106 106)⟩⟩,⟨⟨⟨Z331,(R Z6863 u116 116),Z331,Z331⟩,Z1818,Z3684,Z5042⟩,⟨(R u74 Z605 74),Z2199,Z4235,Z5339⟩,⟨Z1148,Z2456,Z4740,(R Z5510 u90 90)⟩,⟨(R u29 Z1476 29),(R (R Z3260 u125 125) u128 128),(R Z4875 u102 102),(R Z5674 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5742,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u29 Z1568 29),Z3464,(R Z4945 u106 106)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R (R Z1865 u104 104) u116 116),Z3758,(R Z5222 u90 90)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u124 Z2276 124),(R Z4451 u90 90),(R Z5389 u102 102)⟩,⟨(R u29 Z1261 29),(R u49 Z2586 49),(R Z4792 u106 106),Z5546⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6315 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1629 u16 16),Z3566,Z4973⟩,⟨⟨Z542,(R (R Z7444 u16 16) u80 80),Z542,Z542⟩,(R u39 Z1984 39),Z3880,(R Z5249 u102 102)⟩,⟨Z986,(R u45 Z2312 45),(R Z4555 u102 102),(R (R (R Z5436 u86 86) u90 90) u106 106)⟩,⟨Z1408,Z3012,(R Z4819 u106 106),(R Z5597 u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1735,Z3617,(R Z5003 u102 102)⟩,⟨⟨Z565,(R (R (R (R Z7478 u16 16) u80 80) u116 116) u128 128),Z565,Z565⟩,Z2083,(R Z4095 u106 106),(R Z5284 u102 102)⟩,⟨(R Z1039 u116 116),(R u45 Z2398 45),(R Z4655 u106 106),(R Z5468 u86 86)⟩,⟨(R u124 Z1446 124),(R (R u124 (R Z3103 u116 116) 124) u128 128),Z4843,(R Z5642 u90 90)⟩⟩,⟨⟨⟨(R Z349 u103 103),(R (R Z7069 u16 16) u80 80),(R Z349 u103 103),(R Z349 u103 103)⟩,Z1822,Z3710,Z5196⟩,⟨(R u45 (R u29 Z637 29) 45),Z2224,Z4258,Z5358⟩,⟨(R Z1170 u24 24),(R Z2460 u16 16),Z4746,(R Z5516 u90 90)⟩,⟨(R u29 Z1483 29),Z3333,Z4893,(R Z5688 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5760 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1582 93),Z3527,(R (R Z4953 u86 86) u90 90)⟩,⟨⟨Z512,(R (R Z7409 u16 16) u80 80),Z512,Z512⟩,(R (R Z1870 u104 104) u116 116),Z3762,(R Z5228 u106 106)⟩,⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R u124 Z2287 124),Z4491,Z5407⟩,⟨(R Z1329 u58 58),(R (R Z2626 u116 116) u119 119),(R (R Z4800 u86 86) u90 90),(R Z5554 u102 102)⟩⟩,⟨⟨⟨Z158,Z6541,Z158,Z158⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),Z3572,(R Z4980 u90 90)⟩,⟨⟨Z546,(R (R Z7451 u16 16) u80 80),Z546,Z546⟩,(R u39 Z1999 39),Z3884,Z5257⟩,⟨Z992,(R u45 Z2331 45),Z4568,(R (R Z5445 u86 86) u102 102)⟩,⟨Z1414,(R u124 Z3030 124),(R Z4826 u90 90),(R Z5602 u90 90)⟩⟩,⟨⟨⟨Z300,Z6807,Z300,Z300⟩,Z1765,Z3633,Z5011⟩,⟨⟨(R Z590 u16 16),(R Z7495 u116 116),(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z2157 u58 58),Z4191,Z5298⟩,⟨(R u29 Z1051 29),(R u109 Z2420 109),Z4691,(R (R Z5480 u86 86) u102 102)⟩,⟨(R Z1460 u90 90),Z3211,(R Z4850 u102 102),(R Z5656 u106 106)⟩⟩,⟨⟨⟨Z353,(R (R (R Z7081 u16 16) u80 80) u128 128),Z353,Z353⟩,Z1829,Z3716,(R Z5201 u106 106)⟩,⟨(R Z747 u16 16),Z2240,Z4292,(R Z5366 u106 106)⟩,⟨(R Z1200 u119 119),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),Z4770,(R Z5525 u106 106)⟩,⟨(R u29 Z1501 29),Z3352,Z4923,Z5701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z5802 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u93 Z1592 93),Z3533,(R Z4960 u86 86)⟩,⟨⟨Z519,(R (R (R Z7415 u16 16) u80 80) u104 104),Z519,Z519⟩,Z1925,Z3793,(R Z5235 u90 90)⟩,⟨Z969,(R u45 Z2298 45),(R Z4519 u102 102),(R Z5420 u86 86)⟩,⟨Z1376,(R (R Z2654 u56 56) u60 60),(R (R Z4806 u86 86) u106 106),(R Z5571 u106 106)⟩⟩,⟨⟨⟨Z172,(R (R Z6733 u16 16) u80 80),Z172,Z172⟩,(R u49 (R u1 Z1679 1) 49),Z3579,(R Z4986 u90 90)⟩,⟨⟨Z555,(R (R (R Z7455 u16 16) u80 80) u116 116),Z555,Z555⟩,(R u39 Z2032 39),(R Z4015 u102 102),Z5262⟩,⟨Z999,(R u45 (R u39 Z2384 39) 45),(R (R Z4595 u102 102) u106 106),(R Z5453 u86 86)⟩,⟨Z1419,(R u124 Z3034 124),(R (R Z4831 u90 90) u106 106),(R (R (R Z5618 u90 90) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u39 Z310 39),Z6841,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1811,Z3675,(R Z5023 u102 102)⟩,⟨⟨(R u74 Z595 74),(R (R Z7742 u104 104) u116 116),(R u74 Z595 74),(R u74 Z595 74)⟩,(R (R Z2161 u10 10) u58 58),Z4216,(R Z5322 u86 86)⟩,⟨(R (R Z1117 u24 24) u54 54),Z2435,Z4735,(R Z5494 u86 86)⟩,⟨(R u29 Z1472 29),Z3235,Z4858,(R Z5663 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z379 u6 6) u16 16) u24 24),(R Z7324 u104 104),(R (R (R Z379 u6 6) u16 16) u24 24),(R (R (R Z379 u6 6) u16 16) u24 24)⟩,Z1833,Z3724,(R Z5210 u86 86)⟩,⟨(R (R Z772 u77 77) u80 80),Z2246,Z4310,(R Z5373 u102 102)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R (R (R u113 Z2521 113) u114 114) u117 117) u121 121),(R Z4775 u102 102),Z5532⟩,⟨(R u29 Z1554 29),Z3397,(R Z4928 u102 102),(R (R Z5718 u102 102) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15163 ok15163)
