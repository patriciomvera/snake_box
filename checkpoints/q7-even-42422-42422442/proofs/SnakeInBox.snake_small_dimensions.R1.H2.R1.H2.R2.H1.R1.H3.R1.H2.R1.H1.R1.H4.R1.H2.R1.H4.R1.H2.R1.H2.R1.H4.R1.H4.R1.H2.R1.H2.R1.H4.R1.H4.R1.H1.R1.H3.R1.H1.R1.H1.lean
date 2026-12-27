import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s33454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 936845489046421518) (lf 57349)) (node (lf 1843345) (lf 1135006073083625524) (lf 1843345) (lf 1843345)) (node (lf 17114325151) (lf 9298275991627431346204) (lf 17114325151) (lf 17114325151)) (node (lf 843811) (lf 1008918473160097856) (lf 843811) (lf 843811))) (node (node (lf 9740061023700435124228) (lf 3359031) (lf 828759099465728036) (lf 9740061023700435124228)) (node (lf 11745452171) (lf 1135023662652096579) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 9372080983420424912926) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080093924) (lf 828747552714588168) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 96217938911367) (lf 3391869) (lf 1099005864239333480) (lf 96217938911367)) (node (lf 12148170899) (lf 7822230214356251344912) (lf 12148170899) (lf 12148170899)) (node (lf 5436416017) (lf 963864884029161516) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 138004682637422) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 1144003926019784732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279119913) (lf 1008892084880736284) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007711) (lf 8264961099116549947444) (lf 1007711) (lf 1007711)) (node (lf 8121131065) (lf 91268592222216) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1335443) (lf 3440913) (lf 8707601874500905631764) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 109955995140131) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412128261) (lf 9150359766565317345310) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 1135043453861691456) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3195205) (lf 130852890460196) (lf 11476770955)) (node (lf 97318390243469) (lf 1144037459110920259) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 954863182198259752) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 10403020812) (lf 8389501005) (lf 8389501005))) (node (node (lf 97316511015053) (lf 89619861667856) (lf 127556503011396) (lf 97316511015053)) (node (lf 93091568025198314593337380) (lf 918813493921579024) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 9371954890327439704108) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028053) (lf 13288824902) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905047) (lf 1116982328389730334) (lf 14429905047) (lf 14429905047)) (node (lf 1548459) (lf 7895990175650529263644) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 9150503893848021368884) (lf 2056395) (lf 2056395)) (node (lf 1007723) (lf 108860778528776) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 127553281785876) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 123158389325888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 9150404802561591132190) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676933) (lf 8265105227498765598796) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049483) (lf 3408215) (lf 9076626837863919976486) (lf 95118293049483)) (node (lf 61026049810447) (lf 9371648630159615164432) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 1135017065582231592) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1130494776941264932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14027202705) (lf 1008895936393117712) (lf 135253889826896) (lf 14027202705)) (node (lf 1499191) (lf 9298077826646756917264) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 9297978763947629002798) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827109511223) (lf 15973179502) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 221203) (lf 139648916504616) (lf 221203) (lf 221203)) (node (lf 4362575917) (lf 8264961085922410414108) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 1008906378532094006) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 8707529812508821061644) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 7674728322658879438870) (lf 4764917767)) (node (lf 57727112241161) (lf 954875282128011340) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 8265060166213724373022) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 9372081013107238862932) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980976582788) (lf 3211625) (lf 1098979475960266808) (lf 7527046286980976582788)) (node (lf 131403384938639) (lf 774698305040252944) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681615) (lf 1144050653250650152) (lf 16040681615) (lf 16040681615)) (node (lf 909417) (lf 1130531060959739942) (lf 909417) (lf 909417))) (node (node (lf 46731190509573) (lf 810733699330375708) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968320663) (lf 9372080975723843518480) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 9150503890549486485550) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421687) (lf 8559919828922833928200) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8117414155484147122316) (lf 954858789453594670) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 9371846795140289593372) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 8265105215404137693238) (lf 15101321431) (lf 15101321431)) (node (lf 1040481) (lf 8707745985290935238668) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 108861181181966) (lf 1106053)) (node (lf 1351843) (lf 107214598045750) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 819741997224230942) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 963886874261880896) (lf 1925349) (lf 1925349))) (node (node (lf 9740205152083120300036) (lf 3211577) (lf 1071953479344177188) (lf 9740205152083120300036)) (node (lf 59926403915789) (lf 1008923970718318659) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 819750793317302312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136355080077512) (lf 1044920334828765192) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 6420178585566483398790) (lf 3506557) (lf 108863999754296) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 9297969740255699828752) (lf 16308920467) (lf 16308920467)) (node (lf 14027432081) (lf 1144008871808335916) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 1044936279022436408) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30238650327047) (lf 819744752982736926) (lf 30238650327047) (lf 30238650327047)) (node (lf 136901614297269) (lf 6641602571436743295004) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827037) (lf 954862082686713908) (lf 1827037) (lf 1827037)) (node (lf 136905775554745) (lf 936845488643768328) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 872488965) (lf 3358995) (lf 828759098391986196) (lf 872488965)) (node (lf 810742502000967812) (lf 112161125400640) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747322053) (lf 8264925058224903012382) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 9298077857433082495048) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3260743) (lf 828759099599945766) (lf 1155085)) (node (lf 130304007577741) (lf 1144052854756982908) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 1144014369366392872) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824868412175078228012) (lf 1130533258238197772) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11879456911) (lf 810737552788455440) (lf 135253084520516) (lf 11879456911)) (node (lf 134702322573461) (lf 1116971880478670864) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 7379508373079091216430) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641074869) (lf 1130534361642156102) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1237141) (lf 95668450738216) (lf 1237141) (lf 1237141)) (node (lf 1564843) (lf 810733699129049116) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 9298113875234985246772) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 127552476479496) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 135249863294996) (lf 13221601413)) (node (lf 127005338427527) (lf 138549404860480) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736550504384708614) (lf 954849988058808350) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 9150593979034708475980) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787525) (lf 3391835) (lf 8560226090190170095654) (lf 112709673787525)) (node (lf 11142328842320922066958) (lf 7822131135164449013776) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707800064226900869260) (lf 1117004865827602472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 1044925283906158628) (lf 8523735087) (lf 8523735087))) (node (node (lf 3422740499) (lf 1116971880478695440) (lf 134155988795496) (lf 3422740499)) (node (lf 30239992635415) (lf 9150539902853831098384) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098995421161226388) (lf 963865983540789294) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975162455) (lf 16510050422) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269907) (lf 918828892922937388) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 918820090991345692) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 7527172402059630149686) (lf 14832803997) (lf 14832803997)) (node (lf 1148555360443678942) (lf 792723703766220812) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208302727) (lf 3375405) (lf 9002947939163911618582) (lf 11208302727)) (node (lf 57728185999369) (lf 1008918473160097859) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 8265096195010743402526) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 9372062999808240975958) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204103) (lf 3244397) (lf 13288996934) (lf 17043571204103)) (node (lf 8781505959783715651726) (lf 8264916043329066860560) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074081079438) (lf 7895990184446622285868) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7315726417) (lf 101166882185272) (lf 7315726417) (lf 7315726417))) (node (node (lf 10182981059645083369476) (lf 85766403784732) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 7379409283991684235292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 8265105211006091182126) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 82472499068936) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551960982613777399822) (lf 1116988376039227438) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 9298077833243826683932) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 9298276005921082507318) (lf 17114587351) (lf 17114587351)) (node (lf 8389599329) (lf 114358605185036) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 135249460641806) (lf 1597573)) (node (lf 1351717) (lf 954863187500105782) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1134993975837786142) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1144030862041055296) (lf 1925351) (lf 1925351))) (node (node (lf 13490004101) (lf 3506491) (lf 8560118002699601379364) (lf 13490004101)) (node (lf 11068532865973856059404) (lf 1117015863829921888) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7181279307) (lf 98960341893160) (lf 7181279307) (lf 7181279307)) (node (lf 16040960235) (lf 698139315498287116) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 3408255) (lf 129754720993336) (lf 44531361898505)) (node (lf 31339638579221) (lf 7527091316375616405520) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085556937) (lf 8265060173910305767468) (lf 123709085556937) (lf 123709085556937)) (node (lf 112434676557187077582258228) (lf 1130517868833275972) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10671546515) (lf 900809546275553310) (lf 10671546515) (lf 10671546515)) (node (lf 516157) (lf 7895981168451274506268) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 1135006070465888308) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933496) (lf 101164197019656) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 1071953478270435348) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 116553870237760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 7379508364282998194206) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 9150593976835685220424) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 3391821) (lf 1044931881714122790) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 6641530507245635469328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 117653516058664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 16845488142) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 97316510998665) (lf 107212047908880) (lf 129755660517446) (lf 97316510998665)) (node (lf 134702859460773) (lf 7822320286348798918672) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544200348022960848916) (lf 9297969756748374245422) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9298276040563618513108) (lf 1130533262801600592) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416376969) (lf 112155286634531) (lf 12416376969) (lf 12416376969)) (node (lf 1466523) (lf 8264952078723155656732) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 9150593965840568942644) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527069) (lf 135249057988616) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 91269531746326) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 139646432993344) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 1134993975837982750) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 9372062994310682837068) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093893) (lf 3375457) (lf 134151559610406) (lf 112710479093893)) (node (lf 131403519221931) (lf 9371657637358869921808) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027415751) (lf 1117009263874179112) (lf 14027415751) (lf 14027415751)) (node (lf 17114718439) (lf 138000521805862) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 1143993478645571600) (lf 135255768875116) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 9150548910053085855760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 1144009971319963694) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775538359) (lf 1130537662458789992) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10478164980977407000588) (lf 1135001675037114412) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 1116978477548437532) (lf 8389107741) (lf 8389107741)) (node (lf 9298167940976408625308) (lf 7896125297933001785398) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9408965512754617893054) (lf 936845488912203788) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355835527) (lf 3506477) (lf 135249997512726) (lf 13355835527)) (node (lf 3154485291) (lf 1135019267223158860) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 9150548917749667250206) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258153) (lf 9372081019704308629600) (lf 7047258153) (lf 7047258153))) (node (node (lf 96216999387275) (lf 3482023) (lf 1071971072335528016) (lf 96216999387275)) (node (lf 97318457409680) (lf 783705504295010320) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 8264952087519248678956) (lf 1712209) (lf 1712209)) (node (lf 111830139851395719213236274) (lf 138001998282822) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 117110136283283) (lf 918820090991370268) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 8264852999531353325596) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 9150593962542034059310) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9150697582724241866934) (lf 7231862342004387381256) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8191210140077751713934) (lf 107214463828020) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 9298113862040845713436) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 954873077803057216) (lf 17114587295) (lf 17114587295)) (node (lf 8389402689) (lf 135249326424076) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 6789077440436839301140) (lf 1597575)) (node (lf 55528894341157) (lf 1008913531129298998) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 7527046288075924013086) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1144031961552699456) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3440961) (lf 108862657576996) (lf 1006739467)) (node (lf 130304007577771) (lf 1135030259721961539) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 1135006070465789992) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 138000521592844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023080250851336) (lf 734172510832263184) (lf 9076843020541638803512) (lf 1225023080250851336)) (node (lf 64325255864357) (lf 9150404794865009737744) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 8265105209906579554348) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 16845930564) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282224791) (lf 954852741804097566) (lf 12282224791) (lf 12282224791)) (node (lf 417835) (lf 9371720694350722990108) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 9298059832039456702516) (lf 1826971) (lf 1826971)) (node (lf 136905574121656) (lf 7674728314962298044424) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 101165002326036) (lf 4630683653)) (node (lf 30239724199943) (lf 117660831105088) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412634141899923931268) (lf 819741997895434270) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 9372062992111659581512) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217805837) (lf 3391829) (lf 1107982276497424422) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 7895909104260166680592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 139646432968744) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 1130512368188047382) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 114910844559501) (lf 918813493921603600) (lf 127557308317776) (lf 114910844559501)) (node (lf 9002857885867424759956) (lf 9371846788543219826704) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 7527091332868290822190) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298262528114529304756) (lf 15570526312) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1515657) (lf 123156241842216) (lf 1515657) (lf 1515657)) (node (lf 2056347) (lf 7379517370382741323804) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 9372080995515052818484) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054703804) (lf 792711609138135052) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1543626759) (lf 3162407) (lf 1062946279149895702) (lf 1543626759)) (node (lf 22542605918217) (lf 1135017065582231619) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 9298059819944828796958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 9298167936022699835476) (lf 16040927463) (lf 16040927463))) (node (node (lf 7526974222789667537028) (lf 3162467) (lf 12349472824) (lf 7526974222789667537028)) (node (lf 105015240155279) (lf 918813493921382416) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040730823) (lf 1144031961552699432) (lf 16040730823) (lf 16040730823)) (node (lf 1144045712696983726) (lf 1130517866820010022) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 774708756574732316) (lf 8781713156148537688168) (lf 1220629)) (node (lf 135802102669463) (lf 9298167898639304491024) (lf 135802102669463) (lf 135802102669463)) (node (lf 12617996332616565440534) (lf 9298059828740921819182) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775440087) (lf 1130538762775740532) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10537312397) (lf 95668450885678) (lf 10537312397) (lf 10537312397)) (node (lf 12684992669) (lf 7896107269240841109532) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 9371864823832450269238) (lf 6510338079) (lf 6510338079)) (node (lf 8523849793) (lf 101164465455116) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 7305658333200028598407) (lf 3506479) (lf 7305658340891777351716) (lf 7305658333200028598407)) (node (lf 7181033515) (lf 1144026468625399884) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614601) (lf 9298167906335885885470) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 1130493675550572552) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11745239183) (lf 3449251) (lf 16376004724) (lf 11745239183)) (node (lf 11879678096) (lf 9297942718657935556624) (lf 11879678096) (lf 11879678096)) (node (lf 6510223437) (lf 9297978762848117375020) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 2056368) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 1116982328255512604) (lf 12147925125) (lf 12147925125)) (node (lf 66524816023607) (lf 810733698323644444) (lf 66524816023607) (lf 66524816023607)) (node (lf 761939) (lf 9372062977818008420398) (lf 761939) (lf 761939)) (node (lf 8121147497) (lf 792724803009429512) (lf 8121147497) (lf 8121147497))) (node (node (lf 1843359) (lf 963869287243235380) (lf 1843359) (lf 1843359)) (node (lf 12819292319) (lf 9371909845535072895004) (lf 12819292319) (lf 12819292319)) (node (lf 15101305041) (lf 1135017065582231616) (lf 15101305041) (lf 15101305041)) (node (lf 794689) (lf 9076473702282449567758) (lf 794689) (lf 794689)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 11812323342) (lf 155653)) (node (lf 123155906789520) (lf 1144013272338382900) (lf 123155906789520) (lf 123155906789520)) (node (lf 1144019320927797406) (lf 9372062967922403770396) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 942187) (lf 1117004865827602496) (lf 942187) (lf 942187))) (node (node (lf 9740205138888510980100) (lf 3408183) (lf 11812503588) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 1144030864524427348) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 94562295316520) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 1130517864806744072) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671480967) (lf 3416479) (lf 1071986465498316908) (lf 10671480967)) (node (lf 16308936883) (lf 7896017190651223769104) (lf 16308936883) (lf 16308936883)) (node (lf 6510223377) (lf 1008900880973955116) (lf 6510223377) (lf 6510223377)) (node (lf 68727329415221) (lf 1130517868027969592) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 1144000075715338268) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 1134992876326158364) (lf 66524816023593) (lf 66524816023593)) (node (lf 680011) (lf 9297978767246163886132) (lf 680011) (lf 680011)) (node (lf 66528306077753) (lf 8560036922513145774088) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1597587) (lf 3457297) (lf 792724803814735892) (lf 1597587)) (node (lf 99517413499013) (lf 109962102112320) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 783713200876404766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1144050653250650176) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3260741) (lf 134151425392676) (lf 13624254603)) (node (lf 130304007577765) (lf 1144037463741677664) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 1008906378532012072) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389500973) (lf 9396248588) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956873) (lf 774708755769425936) (lf 129755526299716) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 954842291477413904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 9372080991117006307372) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028021) (lf 16845946950) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782145171) (lf 1134996726899245086) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 8264925057125391384604) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 9298077846437966217268) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 114358336749576) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 129752305074196) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 136350381572160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47833655336967) (lf 9297978755151535980574) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906676901) (lf 9150548943038434689100) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093899) (lf 3424599) (lf 107763280150566) (lf 112710479093899)) (node (lf 61026049777679) (lf 711647910256951312) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 1144024264971190312) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 96768029392923) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7674638247921714299016) (lf 1008885487811190800) (lf 8707908152260916215888) (lf 7674638247921714299016)) (node (lf 31339772698647) (lf 9371864802941729341456) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 900815587818078254) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440148023) (lf 16846274670) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 221195) (lf 810742501865848876) (lf 221195) (lf 221195)) (node (lf 4362575901) (lf 9150404801462079504412) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 1116992771199598646) (lf 15101304989) (lf 15101304989)) (node (lf 8523800687) (lf 792716007184711692) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 107762206408726) (lf 4765048839)) (node (lf 31338833158153) (lf 954875276826345539) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 9150503881753393463326) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 9150593984532266614870) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3309929) (lf 1107986675215024184) (lf 1171471)) (node (lf 7010555477762724118670) (lf 7379472327789397770256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040648847) (lf 1144052852273938472) (lf 16040648847) (lf 16040648847)) (node (lf 7449944145) (lf 1130533259983028262) (lf 7449944145) (lf 7449944145))) (node (node (lf 46732801187861) (lf 819744752848519196) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 6346391615862070296604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 9298077843139431333934) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805995245751) (lf 8781280757807751200776) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302559) (lf 1008901984982138926) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 7896125283639350624284) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 9150593966940080570422) (lf 1843423) (lf 1843423)) (node (lf 1040449) (lf 9076680866765797359628) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 127552879132686) (lf 1138821)) (node (lf 1368227) (lf 900819991971561526) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 86865713889310) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1008922871206674496) (lf 1990885) (lf 1990885))) (node (node (lf 9731907719) (lf 3359035) (lf 1098975077108449316) (lf 9731907719)) (node (lf 11068316684945203691532) (lf 1008923977362178134) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249747592) (lf 900815587817930792) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 1130531058946473992) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 3539325) (lf 114361557975096) (lf 1187857)) (node (lf 8929043885775664726162) (lf 9371756716550672252944) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 7527172396562072010796) (lf 15101206729) (lf 15101206729)) (node (lf 68727329300533) (lf 1130531062167699512) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47830836371463) (lf 89620801388574) (lf 47830836371463) (lf 47830836371463)) (node (lf 16711622839) (lf 6715389547731715719196) (lf 16711622839) (lf 16711622839)) (node (lf 1810643) (lf 963869282075672628) (lf 1810643) (lf 1810643)) (node (lf 136905775456441) (lf 11812274184) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1409359877) (lf 3195157) (lf 11812372500) (lf 1409359877)) (node (lf 1026919682631049378) (lf 112155286855744) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 9150368773764572102686) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 9371864833728054919240) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944059559947) (lf 3293511) (lf 882802295128490022) (lf 15944059559947)) (node (lf 130304812884133) (lf 1144052852273938499) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 109955995140136) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1130537656284774412) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14026940559) (lf 819744752043212816) (lf 114362497499206) (lf 14026940559)) (node (lf 101716973625493) (lf 1134986279256588304) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 7896017207143898185774) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 13959913552) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10134659209) (lf 98966985670696) (lf 10134659209) (lf 10134659209)) (node (lf 1564827) (lf 7379508363183486566428) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 9371900851529957670964) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 129751499767816) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 8707908119275567382548) (lf 11074183301)) (node (lf 127005875298439) (lf 138546787147840) (lf 127005875298439) (lf 127005875298439)) (node (lf 14430052551) (lf 963857187447767070) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 9298167931624653324364) (lf 1892455) (lf 1892455))) (node (node (lf 112710479126669) (lf 3473755) (lf 127554489745446) (lf 112710479126669)) (node (lf 11142328850567594852366) (lf 8264852992934283558928) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898132620) (lf 1135019264605519912) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718443) (lf 1130531060825522212) (lf 17114718443) (lf 17114718443))) (node (node (lf 82814444134824463330082835) (lf 1134996725959720976) (lf 135255500439656) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 9298113855443775946768) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 1008901980485582894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975031351) (lf 16846340214) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269899) (lf 1008900885470511148) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 954848888547180572) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 8265042165009354391606) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678910) (lf 8707601870102859120652) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13355786375) (lf 3391789) (lf 127553416003606) (lf 13355786375)) (node (lf 10920940888539839889416) (lf 1008918479804039244) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 44535120437257) (lf 9150539910550412492830) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 9372081014206750490710) (lf 15503777959) (lf 15503777959))) (node (node (lf 25839664226311) (lf 3285391) (lf 13960085584) (lf 25839664226311)) (node (lf 8781505959783715618958) (lf 9150359758868735950864) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 8264925065921484406828) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 893009) (lf 101166881923128) (lf 893009) (lf 893009))) (node (node (lf 10537312403) (lf 107212853215260) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 7526983236581629083676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 9150548926545760272430) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805189939383) (lf 6125057697579801018376) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10671546511) (lf 1135002771931029550) (lf 10671546511) (lf 10671546511)) (node (lf 4228309039) (lf 9371864809538799108124) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 9372062982216054931510) (lf 14967038111) (lf 14967038111)) (node (lf 8389599297) (lf 8707800028486463782924) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 8707908115977032499214) (lf 1138823)) (node (lf 29140078370853) (lf 963870386754863158) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 1144001175226744862) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1008923970718318656) (lf 1990887) (lf 1990887))) (node (node (lf 13490069641) (lf 3350935) (lf 8707691955289546227748) (lf 13490069641)) (node (lf 11068532865973856010252) (lf 1117015860944044099) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5167996939) (lf 900818886352863272) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 1130484879725854732) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 3506559) (lf 130854232637496) (lf 44531361882121)) (node (lf 29140480991253) (lf 7822239221555506102288) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724066449) (lf 9150503889449974857772) (lf 114912724066449) (lf 114912724066449)) (node (lf 112434676557187076642734132) (lf 13153894427) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12282159251) (lf 900827138461597726) (lf 12282159251) (lf 12282159251)) (node (lf 499763) (lf 8264916049926136627228) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 1144013269854847028) (lf 1827027) (lf 1827027)) (node (lf 136905708437688) (lf 8560117987306438590472) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 7231952420594004721684) (lf 2483134469)) (node (lf 1368103) (lf 116561319460928) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 8264952079822667284510) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564517) (lf 9298167929425630068808) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 3457357) (lf 1062946280223637542) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 6715317483540607893520) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114897932) (lf 123151745286184) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 96766956363796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697043081) (lf 900809545336029200) (lf 130855172161606) (lf 114908697043081)) (node (lf 134702322458773) (lf 8265042144118633463824) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879316) (lf 9371756733043346669614) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9298276040563618513076) (lf 1130534362313244752) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1220745) (lf 112161125400616) (lf 1220745) (lf 1220745)) (node (lf 2056371) (lf 9150395794262824747036) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 9298167918430513791028) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527037) (lf 8707908112678497615880) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 828759098526203926) (lf 1006706695)) (node (lf 1035927981061849222) (lf 139651063988288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503909063) (lf 1144001175226941470) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 9372081008709192351820) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835717) (lf 3408225) (lf 135251071254566) (lf 112711552835717)) (node (lf 105015240155303) (lf 810727101253877776) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730827) (lf 1135023662652096552) (lf 16040730827) (lf 16040730827)) (node (lf 140203773452463) (lf 828753601303609382) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 734173611149213724) (lf 134156391448686) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 9298122862643030704144) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232641372183) (lf 7822320302841473335342) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204444672231) (lf 1130538761970434152) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10478164998020038606868) (lf 1135001672419401772) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 1134992876326354972) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 8265060179407863906358) (lf 1826911) (lf 1826911)) (node (lf 8523849849) (lf 11812306956) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 792724804888477732) (lf 11208417415)) (node (lf 3020251147) (lf 1135019264605519939) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147973) (lf 9298122870339612098590) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032777) (lf 9372081032898448162936) (lf 8121032777) (lf 8121032777))) (node (node (lf 9731956875) (lf 3359091) (lf 15570698344) (lf 9731956875)) (node (lf 11879694508) (lf 7895990169053459496976) (lf 11879694508) (lf 11879694508)) (node (lf 53331750395977) (lf 819749694476828716) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 114361021456464) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 1008895937198424092) (lf 10537312389) (lf 10537312389)) (node (lf 31339772813353) (lf 9150296715071022415900) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553853078) (lf 9298167915131978907694) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372058511608756486326) (lf 90169080578056) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302685) (lf 918833290969448500) (lf 1302685) (lf 1302685)) (node (lf 8523341871) (lf 8265105201110486532124) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 963880277192015936) (lf 1843297) (lf 1843297)) (node (lf 991329) (lf 8707908114877520871436) (lf 991329) (lf 991329))))) (node (node (node (node (lf 1204363) (lf 3244303) (lf 7674521155976508391444) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 1135007172595253302) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 7822194193255813709854) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1117015860944044096) (lf 1925315) (lf 1925315))) (node (node (lf 5033271307) (lf 3473729) (lf 114360215797796) (lf 5033271307)) (node (lf 95119232770189) (lf 1135030264486920288) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 1144013269854748712) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1130504670935449612) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250834952) (lf 702640711203520528) (lf 108864805060676) (lf 1225023080250834952)) (node (lf 64325255864341) (lf 9297978747454954586128) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 9150548925446248644652) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 1130531062973005892) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429708439) (lf 1008895937332641822) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558540946620442) (lf 6715398554930970476572) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 9371846808334429126708) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 107761266884616) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 9076626827968315326484) (lf 4630814725)) (node (lf 56628540203047) (lf 123151745286179) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 7379517371482252951582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 9372081006510169096264) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 101166210285606) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 8264843985735028801552) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 918844280247222312) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598572) (lf 10403102742) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11879456905) (lf 954852740864573456) (lf 129756331606096) (lf 11879456905)) (node (lf 9002839869819446395028) (lf 7896125277042280857616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319253) (lf 7896026214343152943150) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040562678857908) (lf 16846225512) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 101165137297544) (lf 123158389325864) (lf 101165137297544) (lf 101165137297544)) (node (lf 9224227824150015983770) (lf 7527091322972686172188) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 900819985864589366) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054572732) (lf 78074720927756) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 1098975076168925206) (lf 2617368583)) (node (lf 57727112241189) (lf 1135017070347386952) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 9371846796239801221150) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 9371954912317672259668) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046280383705464964) (lf 3195235) (lf 1044936280431722552) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 1008885487810969616) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027382927) (lf 1117015860944044072) (lf 14027382927) (lf 14027382927)) (node (lf 7449976937) (lf 11141341222) (lf 7449976937) (lf 7449976937))) (node (node (lf 29139004465171) (lf 774704902311346204) (lf 9003074085033454960744) (lf 29139004465171)) (node (lf 135801968418983) (lf 9371954874934276915216) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248672278) (lf 9371846805035894243374) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775440055) (lf 792710509358055432) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12684861581) (lf 95662008434734) (lf 12684861581) (lf 12684861581)) (node (lf 16980091053) (lf 8265042150715703230492) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 8265096208204882935862) (lf 8523604055) (lf 8523604055)) (node (lf 1040505) (lf 8707691942095406694412) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1122313) (lf 3391797) (lf 91270471270436) (lf 1122313)) (node (lf 11745468587) (lf 1008922875703066708) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 9371954882630858309662) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 747682759421771784) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96217938911371) (lf 3187075) (lf 16510222454) (lf 96217938911371)) (node (lf 1466419) (lf 810727102059282448) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 900814488306450476) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 127555160989800) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408773) (lf 1116978477548462108) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136297) (lf 819740897712603164) (lf 66524279136297) (lf 66524279136297)) (node (lf 761931) (lf 9372080992216517935150) (lf 761931) (lf 761931)) (node (lf 8121147449) (lf 6789149491433807593480) (lf 8121147449) (lf 8121147449))) (node (node (lf 1286289) (lf 1008905283517022260) (lf 1286289) (lf 1286289)) (node (lf 17114325175) (lf 9150593952646429409308) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 1144024264971190336) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162371) (lf 792723703900438542) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286739) (lf 3293443) (lf 1044931880103510030) (lf 286739)) (node (lf 303139) (lf 100066497396790) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 9372080982320913285148) (lf 4362575929) (lf 4362575929)) (node (lf 106994141370981130044981282) (lf 1135019264605519936) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205152082650513412) (lf 3424567) (lf 1044931881579905060) (lf 9740205152082650513412)) (node (lf 8633859947400709554314) (lf 1008923970718318627) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249747652) (lf 918828887084204072) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020816129425608) (lf 10402988040) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11745222791) (lf 3441021) (lf 7674728341350577111096) (lf 11745222791)) (node (lf 12282388627) (lf 8264952072126085890064) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 1116987273641459756) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 12349300792) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30238650327059) (lf 89620801191966) (lf 30238650327059) (lf 30238650327059)) (node (lf 11511308765289750364200) (lf 1144000075715117084) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1007699) (lf 900818886352961588) (lf 1007699) (lf 1007699)) (node (lf 8121032761) (lf 8707610875103090622472) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 7158066364012550996100) (lf 3490065) (lf 7231871355800711905300) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 109955995164736) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 7379481342685233922078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1144052852273938496) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3162439) (lf 135250937036836) (lf 11476787339)) (node (lf 103915728511117) (lf 1135043456478969976) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 1116992771199516712) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 16845471756) (lf 7315497005) (lf 7315497005))) (node (node (lf 97316511015049) (lf 774698305241579536) (lf 130855037943876) (lf 97316511015049)) (node (lf 134702591025331) (lf 963849490866372624) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 6715425586424339398702) (lf 14430134419) (lf 14430134419)) (node (lf 136905641205973) (lf 1130531063107223622) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 118209782210711) (lf 1134993975838007326) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 9150368772665060474908) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 9371864822732938641460) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 8560226073697495678984) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 130851816718356) (lf 10000375941)) (node (lf 100617059360903) (lf 136347495456832) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736542807803314182) (lf 900806791725056030) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547845) (lf 9298122895628379537484) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835723) (lf 3539287) (lf 108862791794726) (lf 112711552835723)) (node (lf 11142112669538808283150) (lf 7379409277394614468624) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132676) (lf 954875276826345512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 828752501791981604) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 1008913528579162128) (lf 129757942218856) (lf 1204243)) (node (lf 65424767508519) (lf 7896161305839299887120) (lf 65424767508519) (lf 65424767508519)) (node (lf 990909030104334484) (lf 918829986595995694) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975260759) (lf 16375832692) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1286299) (lf 94568939257900) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 9297978754052024352796) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1135007169977516086) (lf 14832804045) (lf 14832804045)) (node (lf 115457101795695841518534718) (lf 7231799293808627335180) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9597689991) (lf 3424553) (lf 108861718052886) (lf 9597689991)) (node (lf 57728185999397) (lf 963882476215304259) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 9298077834343338311710) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 9298167937122211463254) (lf 16040911015) (lf 16040911015))) (node (node (lf 17043571204107) (lf 3342697) (lf 13154779204) (lf 17043571204107)) (node (lf 8781505959783715651750) (lf 7527046280379342618640) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159878) (lf 6715398563727063498796) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 909393) (lf 1130537658029604902) (lf 909393) (lf 909393))) (node (node (lf 46732801122309) (lf 819740898585133084) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925158) (lf 6641539521041959993372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 8265096203806836424750) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323415) (lf 792711608869699592) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551816850382935736334) (lf 1008901980485607470) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 8265060165114212745244) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 9298167919530025418806) (lf 17114603743) (lf 17114603743)) (node (lf 8523620417) (lf 7674737324360576057356) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 129751902421006) (lf 1204357)) (node (lf 1400995) (lf 918834390481076278) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 954849988058611742) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1117009263874179136) (lf 1876163) (lf 1876163))) (node (node (lf 13490004103) (lf 3391803) (lf 1107982276363206692) (lf 13490004103)) (node (lf 11068532865973856059428) (lf 1135024764781297750) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044949476249731208) (lf 1008901980485435432) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960523) (lf 1130533257969762312) (lf 7449960523) (lf 7449960523))) (node (node (lf 9346855575561) (lf 3359103) (lf 9002947957855609290808) (lf 9346855575561)) (node (lf 1482805) (lf 819734301314039824) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 8265042159511796252716) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 1130533261190987832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 86865915412510) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622837) (lf 774704902110019612) (lf 16711622837) (lf 16711622837)) (node (lf 1810635) (lf 1008905279020466228) (lf 1810635) (lf 1810635)) (node (lf 136905641238713) (lf 1044931879700856840) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 1044931880506163220) (lf 2483101701)) (node (lf 1026915284114751620) (lf 112163272884288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 9297942726354516951070) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 9298122893429356281928) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957888523) (lf 3342663) (lf 936845490657034278) (lf 24740957888523)) (node (lf 130303739076749) (lf 1144052856904466556) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 112155286831144) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 1130512367651176462) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114910844559503) (lf 89619861864464) (lf 8707800060372300988486) (lf 114910844559503)) (node (lf 134702591025317) (lf 1143993478645547024) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 8264952088618760306734) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 16846028880) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237129) (lf 100066497314856) (lf 1237129) (lf 1237129)) (node (lf 2056383) (lf 7527082315773431414812) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 8265105214304626065460) (lf 8389402717) (lf 8389402717)) (node (lf 8389566573) (lf 130851011411976) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 792723704437309462) (lf 13221666949)) (node (lf 819750800901554310) (lf 138551552344128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503794375) (lf 1008893184392560670) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 9371954907919625748556) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552868493) (lf 3539291) (lf 129753513033766) (lf 112711552868493)) (node (lf 11142328850567594819598) (lf 9150296708473952649232) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854107422429315212) (lf 1144026463994478632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485231) (lf 96768164585510) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013707411) (lf 1134986279256612880) (lf 130857722298476) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 9371900831738748370960) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653250196) (lf 1116988373153087534) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204444672243) (lf 1130533264412213352) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1286173) (lf 1008900880973979692) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 963856087936139292) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 9298059833138968330294) (lf 14832738461) (lf 14832738461)) (node (lf 1148555360443547838) (lf 792724803277864972) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10134610055) (lf 3440941) (lf 129752439291926) (lf 10134610055)) (node (lf 10920940896786378440712) (lf 1117004868713644108) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729259970569) (lf 9298113863140357341214) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 9298276029010826690656) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 3408241) (lf 1044949474571255888) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 9297933711458680799248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 810742495222071340) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 860241) (lf 138001058758712) (lf 860241) (lf 860241))) (node (node (lf 12147925139) (lf 900827138327379996) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 7822131141761518780444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 9298122879135705120814) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372063017957968363734) (lf 792723703497785352) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12819095695) (lf 819754099167117364) (lf 12819095695) (lf 12819095695)) (node (lf 4228309023) (lf 8265096193911231774748) (lf 4228309023) (lf 4228309023)) (node (lf 2089183) (lf 9372080996614564446262) (lf 2089183) (lf 2089183)) (node (lf 1024097) (lf 127552744914956) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1204359) (lf 3391755) (lf 8781695092272004923406) (lf 1204359)) (node (lf 24741763391493) (lf 1008906383028650038) (lf 24741763391493) (lf 24741763391493)) (node (lf 1630403) (lf 774706001621647390) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1117010363385823296) (lf 1892547) (lf 1892547))) (node (node (lf 900799099506311300) (lf 3375425) (lf 9002839860469435924516) (lf 900799099506311300)) (node (lf 97318390292645) (lf 1117015865977405536) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175328511995280900106) (lf 918833285130780712) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943819) (lf 738675560435449868) (lf 16040943819) (lf 16040943819))) (node (node (lf 1224988445433233416) (lf 3539327) (lf 134152767569976) (lf 1224988445433233416)) (node (lf 64324987412517) (lf 7896026197850478526480) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556881) (lf 9371864818334892130348) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104933028083) (lf 13154607172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642899) (lf 918823944785068062) (lf 14429642899) (lf 14429642899)) (node (lf 499755) (lf 9150359765465805717532) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 7527172400960118521908) (lf 1827019) (lf 1827019)) (node (lf 1121531563521933496) (lf 8707691939896383438856) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630618117) (lf 3293463) (lf 7305739396888977145876) (lf 4630618117)) (node (lf 30239724216359) (lf 117658683621440) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167502018) (lf 9150395795362336374814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 9371954905720602493000) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217707533) (lf 3539277) (lf 1071953479478394918) (lf 42334217707533)) (node (lf 8707709976289488486540) (lf 702640711002193936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 136347495432232) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 10403086356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879456909) (lf 900827137522073616) (lf 134153707094086) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 9150485859658302554128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726246480931749908) (lf 819750793988456494) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298276040563618382004) (lf 1130537660848177232) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1515669) (lf 112163272884264) (lf 1515669) (lf 1515669)) (node (lf 1400987) (lf 9297969746852769595420) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 9371954894725486215220) (lf 6241820701) (lf 6241820701)) (node (lf 139104127525053) (lf 8781695088973470040072) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 11812388886) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 918844288233209928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 7822320294045380313118) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 8265105231896812109908) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552966797) (lf 3473761) (lf 8707908129171172032550) (lf 112711552966797)) (node (lf 97318524477583) (lf 819734300642836496) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415695) (lf 1144030862041055272) (lf 14027415695) (lf 14027415695)) (node (lf 16040911023) (lf 1130511269750145062) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161436819) (lf 711654507528044572) (lf 135255903092846) (lf 14161436819)) (node (lf 135802102669491) (lf 9371909838938003128336) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 8265042160611307880494) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672215) (lf 1130537662727225452) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10478164998020038606860) (lf 810743601377476654) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058205) (lf 1144000075715313692) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 9150503894947532996662) (lf 6510338135) (lf 6510338135)) (node (lf 1040509) (lf 1044931879969292300) (lf 1040509) (lf 1040509)))) (node (node (node (lf 13355901063) (lf 3408175) (lf 6789149506826970382372) (lf 13355901063)) (node (lf 7181017131) (lf 1144026466477916236) (lf 7181017131) (lf 7181017131)) (node (lf 110514274869385) (lf 9371909846634584522782) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032745) (lf 1130480481410842632) (lf 8121032745) (lf 8121032745))) (node (node (lf 9731956871) (lf 3277173) (lf 15839133804) (lf 9731956871)) (node (lf 97318457409680) (lf 8264925050528321617936) (lf 97318457409680) (lf 97318457409680)) (node (lf 5436448841) (lf 7527091331768779194412) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 138002669371472) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147990677) (lf 1008892084880957468) (lf 12147990677) (lf 12147990677)) (node (lf 66524279136309) (lf 9297870667660967264284) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 9371954891426951331886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 8560027915313891016712) (lf 2039929) (lf 2039929))) (node (node (lf 10671595665) (lf 918833285130903604) (lf 10671595665) (lf 10671595665)) (node (lf 8523341855) (lf 9150548916650155622428) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 1008916274136809536) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 991297) (lf 8781695091172493295628) (lf 991297) (lf 991297))))) (node (node (node (node (lf 1335435) (lf 3375377) (lf 792723704303091732) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1135007169977540662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 7895981169550786134046) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1135030259721961536) (lf 1925283) (lf 1925283))) (node (node (lf 80396297311661228071944203) (lf 3547567) (lf 127554355527716) (lf 80396297311661228071944203)) (node (lf 130303739125925) (lf 1144037459110920227) (lf 130303739125925) (lf 130303739125925)) (node (lf 1925323) (lf 100059853537320) (lf 1925323) (lf 1925323)) (node (lf 8389501035) (lf 882790748511567884) (lf 8389501035) (lf 8389501035))) (node (node (lf 79724190736521) (lf 734173610343907344) (lf 114362363281476) (lf 79724190736521)) (node (lf 64324987297813) (lf 9371765723749927010320) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 9150593961442522431532) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576181) (lf 1130533261996294212) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159239) (lf 1008893184392585246) (lf 12282159239) (lf 12282159239)) (node (lf 1564861) (lf 783712101364776988) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 7896125296833490157620) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 8560172030501967134728) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 107762072190996) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 123156241842240) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 7822239229252087496734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 8265096220299510841420) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 3539285) (lf 8560118003799113007142) (lf 95117487743115)) (node (lf 25841409253391) (lf 9150287701274697891856) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 954873077803057192) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 16845553686) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14026940553) (lf 954842291477438480) (lf 130855843250256) (lf 14026940553)) (node (lf 9002857884217955877012) (lf 8265060158517142978576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 8264961095818015064110) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 15838961772) (lf 2023543) (lf 2023543))) (node (node (lf 237595) (lf 136350381572136) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 7822239228152575868956) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 918834384642506806) (lf 15101305045) (lf 15101305045)) (node (lf 1139548160517701820) (lf 792714907673067532) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4764852231) (lf 3227943) (lf 1107982275423682582) (lf 4764852231)) (node (lf 31338833174537) (lf 1144024264971190339) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 7822338308443889827870) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 9298276022413756923988) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980976582794) (lf 3309923) (lf 1062950678941237304) (lf 7527046286980976582794)) (node (lf 96218744414351) (lf 1134986279256391696) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730767) (lf 1135030259721961512) (lf 16040730767) (lf 16040730767)) (node (lf 909421) (lf 16845684774) (lf 909421) (lf 909421))) (node (node (lf 46732801122323) (lf 783712101566103580) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968418967) (lf 9298275985030361579536) (lf 135801968418967) (lf 135801968418967)) (node (lf 12618104422856248573974) (lf 7896125293534955274286) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775308983) (lf 7674476113383164837896) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14832345229) (lf 900827139535339566) (lf 14832345229) (lf 14832345229)) (node (lf 16980091037) (lf 9150485866255372320796) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 9150539923744552026166) (lf 6376054815) (lf 6376054815)) (node (lf 8523817057) (lf 9002839847275296391180) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 22541129293829) (lf 3424565) (lf 8560036937906308562980) (lf 22541129293829)) (node (lf 11611234443) (lf 1008922871206674499) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 9298275992726942973982) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 1130494775062216712) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671480971) (lf 3219847) (lf 1062977067220303976) (lf 10671480971)) (node (lf 3691421747) (lf 7379508356586416799760) (lf 3691421747) (lf 3691421747)) (node (lf 5436448785) (lf 918828887084367916) (lf 5436448785) (lf 5436448785)) (node (lf 16309182643) (lf 138004279984232) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295670933) (lf 1134996726765027356) (lf 14295670933) (lf 14295670933)) (node (lf 35737953542185) (lf 85766202261532) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007709) (lf 7379517383576880857140) (lf 1007709) (lf 1007709)) (node (lf 66528440295481) (lf 7231871349203642138632) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1843357) (lf 1008905279020490804) (lf 1843357) (lf 1843357)) (node (lf 12819226783) (lf 9298167905236374257692) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 954875276826345536) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 792724803412082702) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 107761669537806) (lf 77978150488493595035746308)) (node (lf 319523) (lf 100060054945846) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 810734797835272222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 1144026463994478656) (lf 1892581) (lf 1892581))) (node (node (lf 9740205152083120300038) (lf 3178809) (lf 1062946280089419812) (lf 9740205152083120300038)) (node (lf 1417261) (lf 1008923975214694486) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 1008900880973791272) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136355080093896) (lf 16845438984) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11745353871) (lf 3473789) (lf 107764488110136) (lf 11745353871)) (node (lf 16308953267) (lf 9150395787665754980368) (lf 16308953267) (lf 16308953267)) (node (lf 15101206733) (lf 1135001672419377196) (lf 15101206733) (lf 15101206733)) (node (lf 68727597867061) (lf 16845832248) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47830836371475) (lf 810737553727979550) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639157) (lf 6420241642551826022428) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608356753915930) (lf 918833285130879028) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775554793) (lf 828759097586679816) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1089541) (lf 3522833) (lf 91269397528596) (lf 1089541)) (node (lf 125905692565637) (lf 109964249595968) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 7895990176750040891422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 9150503904843137646664) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 8707908128071660404772) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 1144050655733727352) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 1135007169977434152) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1130531059214909452) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059465) (lf 783705504496336912) (lf 134153572876356) (lf 114908697059465)) (node (lf 134702322573477) (lf 1008885487811166224) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 810743594733699118) (lf 16309182611) (lf 16309182611)) (node (lf 136905641205941) (lf 1130533262130511942) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7896026205551422750854) (lf 94568939094056) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 9297942725255005323292) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 8265096207105371308084) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 8707800026287440527368) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 134150351650836) (lf 11074117765)) (node (lf 127005875364007) (lf 136352529055808) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 918821190502973470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 9371909871923351961676) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 3359067) (lf 114360350015526) (lf 95117487743109)) (node (lf 11142328850567594852390) (lf 7526983229984559317008) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8117504253868195217548) (lf 1008918473160097832) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960495) (lf 11007123492) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 1116982327450206224) (lf 130857453863016) (lf 1543675923)) (node (lf 65424767508503) (lf 8265096187314162008080) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364884) (lf 954858784151830574) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975260727) (lf 16846323828) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1302683) (lf 94562496806956) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 900805692213428252) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1144014369366474806) (lf 16980353237) (lf 16980353237)) (node (lf 140204310388927) (lf 82472767504396) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 114359276273686) (lf 10134560903)) (node (lf 57727112224777) (lf 1008918477656555596) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 9371864810638310735902) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 9371954913417183887446) (lf 16577781959) (lf 16577781959))) (node (node (lf 25839664226315) (lf 3359083) (lf 1062957276011003972) (lf 25839664226315)) (node (lf 8781442908838841073806) (lf 7895981161854204739600) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999913480043151502) (lf 783720897457799212) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 893033) (lf 101166881374235) (lf 893033) (lf 893033))) (node (node (lf 10182836931262867980292) (lf 89620667170844) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 711654507326717980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 9150539919346505515054) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323383) (lf 78074452492296) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551960982613777399830) (lf 1008913530592428078) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 9150503880653881835548) (lf 4362592287) (lf 4362592287)) (node (lf 1827031) (lf 9371954895824997842998) (lf 1827031) (lf 1827031)) (node (lf 1024121) (lf 108861046964236) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 130851414065166) (lf 1335429)) (node (lf 1466531) (lf 918834384642531382) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 1008893184392364062) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1135023662652096576) (lf 1876131) (lf 1876131))) (node (node (lf 9731907717) (lf 3473723) (lf 101166076067876) (lf 9731907717)) (node (lf 11068532857727317475340) (lf 1135024762163740739) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663051) (lf 1135002771930857512) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 1071941932593037320) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 44531361898509) (lf 3383707) (lf 127555697705016) (lf 44531361898509)) (node (lf 31339638579237) (lf 7379517363785671557136) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206673) (lf 7896125292435443646508) (lf 15101206673) (lf 15101206673)) (node (lf 112434676557187077582389300) (lf 1130537659237564472) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10256777044238822162438) (lf 107212987432990) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136351858475188) (lf 7379472334386467536924) (lf 136351858475188) (lf 136351858475188)) (node (lf 2056413) (lf 1116991671687970868) (lf 2056413) (lf 2056413)) (node (lf 136905708437736) (lf 1071953477465128968) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 1062946279015677972) (lf 4630585349)) (node (lf 1026919682161262724) (lf 116559171977280) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 810734798640676894) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 9371909869724328706120) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143932939) (lf 3162443) (lf 11812519974) (lf 42333143932939)) (node (lf 6936768500368374268044) (lf 702640709391581200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 116553870213160) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 10403037198) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731940489) (lf 79169334018064) (lf 127556637229126) (lf 9731940489)) (node (lf 134702591025301) (lf 7527172381168909221904) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879364) (lf 9150395804158429397038) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664330421) (lf 1130531063778312272) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1515671) (lf 10939269160) (lf 1515671) (lf 1515671)) (node (lf 1466539) (lf 7896017197248293535772) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 9298122882434240004148) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 134149546344456) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 792724803948953622) (lf 13221798021)) (node (lf 1035927981531652258) (lf 139648916504640) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490512007) (lf 1116979577060065310) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 9298276018015710412876) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049477) (lf 3318163) (lf 130853024677926) (lf 95118293049477)) (node (lf 91277957943849737030778894) (lf 9297870661063897497616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898083468) (lf 1008922871206674472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 96768164323366) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 1144003925214478352) (lf 134156257230956) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 8265105194513416765456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1135002771931004974) (lf 1761367) (lf 1761367)) (node (lf 136905775538391) (lf 1130534363923857512) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10478020865789331144716) (lf 1008913530458210348) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 1008892084880932892) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 9371846809433940754486) (lf 16980353181) (lf 16980353181)) (node (lf 1148555359906676926) (lf 828759097855115276) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 130851950936086) (lf 11208351879)) (node (lf 1400875) (lf 1117004865827602499) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 9371900839435329765406) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274537) (lf 9372063005305799114848) (lf 7047274537) (lf 7047274537))) (node (node (lf 9961448974183116652550) (lf 3457393) (lf 1062963873080770640) (lf 9961448974183116652550)) (node (lf 97318524526737) (lf 9371720687753653223440) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071978770662473870) (lf 7527082324569524437036) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657385143260479568) (lf 138001864065092) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14295408787) (lf 918823944650850332) (lf 14295408787) (lf 14295408787)) (node (lf 1515577) (lf 7895918118056491204636) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 9371909855430677545006) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957968363702) (lf 6789140484234552836104) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14966841503) (lf 98966985769012) (lf 14966841503) (lf 14966841503)) (node (lf 8523341879) (lf 9150539909450900865052) (lf 8523341879) (lf 8523341879)) (node (lf 1826975) (lf 918844280247222336) (lf 1826975) (lf 1826975)) (node (lf 1024065) (lf 129751768203276) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 8781713106670514438158) (lf 1335431)) (node (lf 29140078338053) (lf 1008906378532118582) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663171) (lf 7379472335485979164702) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1135024762163740736) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3408193) (lf 107763145932836) (lf 1138699)) (node (lf 97318390292621) (lf 1135030262339436640) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679563) (lf 1008905279020367912) (lf 1679563) (lf 1679563)) (node (lf 16040943787) (lf 96766419492876) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225023080250851340) (lf 123158389325859) (lf 135252279214136) (lf 1225023080250851340)) (node (lf 31339638464533) (lf 8264961079325340647440) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 8265096202707324796972) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905641320661) (lf 13154345028) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671546503) (lf 918821190502998046) (lf 10671546503) (lf 10671546503)) (node (lf 516139) (lf 9297933718055750565916) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 8265042163909842763828) (lf 2056415) (lf 2056415)) (node (lf 136905708339384) (lf 8781478916191355863048) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 7674674278363839266836) (lf 2483200005)) (node (lf 25841275035655) (lf 117653516083264) (lf 25841275035655) (lf 25841275035655)) (node (lf 7822338331541218279556) (lf 9297969747952281223198) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 9298276015816687157320) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932933) (lf 3375445) (lf 1098975077242667046) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 7379400270195359711248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323595) (lf 138546787123240) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 16845537300) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14026940557) (lf 918823943845543952) (lf 135253218738246) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 9298059812248247402512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 7379517380278345973806) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150688575524852891828) (lf 1130538760359821392) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12416360585) (lf 116559171977256) (lf 12416360585) (lf 12416360585)) (node (lf 2056363) (lf 819740898383806492) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 9298276004821570879540) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054703836) (lf 8781713103371979554824) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 1044931880640380950) (lf 4764803079)) (node (lf 31338833174565) (lf 1008916280780783688) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503777927) (lf 9150485867354883948574) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 9150593983432754987092) (lf 6912794663) (lf 6912794663))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 936849889374634040) (lf 6346382602072256233604)) (node (lf 131403519221927) (lf 79169132494864) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966988999) (lf 1008923970718318632) (lf 14966988999) (lf 14966988999)) (node (lf 17114718383) (lf 1130512369261789222) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 89620666974236) (lf 135256305746036) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 9150593946049359642640) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672326) (lf 9150485876150976970798) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204444672183) (lf 1130538762373087342) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 85837127663780156267462668) (lf 819750800632234030) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091061) (lf 7527172387765978988572) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 9298077847537477845046) (lf 8523620447) (lf 8523620447)) (node (lf 8523849825) (lf 7231952416195958210572) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 7231871364596804927524) (lf 13356032135)) (node (lf 3154468875) (lf 1144026463994478659) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035271) (lf 9150593953745941037086) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 738675560167014408) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938927759) (lf 3252619) (lf 15973351534) (lf 96217938927759)) (node (lf 11879694480) (lf 9150368766067990708240) (lf 11879694480) (lf 11879694480)) (node (lf 44535388905489) (lf 8264961094718503436332) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 1441947) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295474325) (lf 1008913529384468508) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558569) (lf 774704900767809564) (lf 35737953558569) (lf 35737953558569)) (node (lf 778333) (lf 9298276001523035996206) (lf 778333) (lf 778333)) (node (lf 8121147509) (lf 8707601867903835865096) (lf 8121147509) (lf 8121147509))) (node (node (lf 1302673) (lf 954862087988478004) (lf 1302673) (lf 1302673)) (node (lf 12819292335) (lf 9298122869240100470812) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 1117002666804314176) (lf 15101321425) (lf 15101321425)) (node (lf 8120967233) (lf 8781713105571002810380) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 1597579) (lf 3408145) (lf 90169885884436) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 1144014371850010678) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 8264916051025648255006) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 1144037459110920256) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3178821) (lf 129753378816036) (lf 9597722763)) (node (lf 130303739125901) (lf 1144037461594194016) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663115) (lf 918834384642424872) (lf 1663115) (lf 1663115)) (node (lf 7315742797) (lf 1130517865075179532) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731956877) (lf 711647910458277904) (lf 8707800059272789360708) (lf 9731956877)) (node (lf 93089501971846011145191444) (lf 900799095143661584) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 9298167914032467279916) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028069) (lf 1130534361507938372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 1008913529518686238) (lf 14429642887) (lf 14429642887)) (node (lf 1548467) (lf 7379481341585722294300) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 8265060178308352278580) (lf 1728667) (lf 1728667)) (node (lf 1007731) (lf 8707745983091911983112) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 108861583835156) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 123151745310784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 8264961087021922041886) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 9371900864724097204300) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787531) (lf 3359063) (lf 8707691956389057855526) (lf 112709673787531)) (node (lf 61026049810471) (lf 9297861653864642740240) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 1008916274136809512) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 747687708499165220) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114910844559497) (lf 963859940119330832) (lf 134154378182736) (lf 114910844559497)) (node (lf 9002857885867424645268) (lf 9150503874056812068880) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 9150404811357684154414) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827109511283) (lf 16846258284) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 253979) (lf 138549404860456) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 7896026204447548293148) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 954863182198341686) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 81373255860236) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617434119) (lf 3260711) (lf 101165136543766) (lf 2617434119)) (node (lf 57728185999399) (lf 1144024269602144328) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 7896125284738862252062) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 9372062998708729348180) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 3178857) (lf 1071957878195994680) (lf 7527046286980775231620)) (node (lf 131403384971407) (lf 6641602564839673528336) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681671) (lf 1144037459110920232) (lf 16040681671) (lf 16040681671)) (node (lf 7449976913) (lf 1044926383417786406) (lf 7449976913) (lf 7449976913))) (node (node (lf 29139004465157) (lf 810737553593761820) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505322663) (lf 9372062961325334003728) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038389123694614) (lf 8265060175009817395246) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310421719) (lf 76974940848136) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 103914386137229) (lf 918829986596020270) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135011022027194524) (lf 9298059818845317169180) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 8523603999) (lf 9371900852629469298742) (lf 8523603999) (lf 8523603999)) (node (lf 8523817025) (lf 107761535320076) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 40134926016521) (lf 3522869) (lf 8707610890496253411364) (lf 40134926016521)) (node (lf 15772000427) (lf 1008922877850550356) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 9372062969021915398174) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 138000521560072) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11745222795) (lf 3375485) (lf 1071984266475061352) (lf 11745222795)) (node (lf 12282405043) (lf 7527082309176361648144) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 954857684640202796) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 138004548419692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136348821) (lf 1134992876326379548) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524816023605) (lf 918820090991149084) (lf 66524816023605) (lf 66524816023605)) (node (lf 778315) (lf 7822239241346715402292) (lf 778315) (lf 778315)) (node (lf 8121131113) (lf 7674593206973476683784) (lf 8121131113) (lf 8121131113))) (node (node (lf 15100780689) (lf 1008913530995081268) (lf 15100780689) (lf 15100780689)) (node (lf 17114325167) (lf 9371954881531346681884) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 963882476215304256) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 828759097989333006) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p33454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237e32688de84a719a412948e58d26169214fc29f0775204e4728812a4ef1b5c8f245678ace49da94ac41500ea15a422c483380be20ca949c5c50a8d4a4631c868289db125c2d244e989d21654276408984ba0d1442c80889117243c445839aa51f0b441dd528d87a60cf2945c5e30bf51db6379876ca51318dc0434169863614b40b4528787ae0cd2942c05f0caa20ca8ccc20b233115363ae83688a9315242c5854ca4d31d742b8443b882610ea47ec59b0b2a15aa450c8a111fa018c934528387420b8a417c8fb105d4a061a18240a4ff166c2b552798826012493c527d892e13aa044c20701110a5e14b82f8a4f718ec24351d785aa475a92cd259115549e62618438a4ef15842d252758bce1692939c1d9008a0362938c65f0d0149be3a6862291b723f446d8604a41b1ae435e87b3241949b632d8680a4d711cc31d921b8cba1a0a041d21b010549a64539224a453182c34040df8036037a044c6552451021e34886bc8003021c000808884a70d5c12952678c6e1a02929d2530d7149964128844a4c70a0c1dd521ba4362282930c1df0301205610386570481027640a809ca4bf240c46985f4a4bb0b5c8eb525b809a06ea90cd21901090a5e1528297077549664678860a4af165426252558c321b6246fc445114a237a929c6190e6148664098893115a11122b9c41508ea48622b8c5710b2615ca904c51d0add45be37986450c4523ae475818e91ef104c8b748eb867e22a242fd24d00ae238c0428811919e20421b5c66700d611621b4c369074e0daa42ec2052411206e42e88f7103520ce1038147068609040c7885f067f23ac419433b867e0e7c19d52518bce112c2b5519980ee46628d2c3ff2349493e2c7858907f61f328eec75723b91cee104804704511cd624b84e68d871cec30587348d7f1b0c30486be8f9f0e941ce87ce920f241c437c8f110dd1c1e38387091c1d49363268678a49709c416552498c9208c2923c5390b4949163798732a4871bcc3228732a4830fdc1b1523ba47644e291fc6070c121b6291ec0b517c9239644988e4843b19048c74033840a00cc144821ca47744fc3c1910aa473027c0845237813e036a91ad18d07761bec18550f18de61cda877d0ef21e21b6c87642558cd20952919c4130b7a16fc21e488591f22212918c09f01b148be0e581c501b148b628f86fe8efb1df4879522b841a09f40125229868a0902913c0170c45489632b8445881a1112911c85511eb23ac47a522185fe0eea90fc20b0cca188a90ec5e309cd2146428921b91fa203a45dc8f911754866021843aa42f188c3d386f90b49485632c86808847102c21148a591f62292909c5910b46131a908c2050439482e3d3920aa41f102c31484690845483614c83baa4171bd42d25209862e18ac01b821e910f081c02f8343047e21661c2885911f6221a903c27b014a0422902c72f0f75480e0cd85eb03e103862f884010f9d037606e800b01c1480627d8116a3ff171421484c68af71e942f487690f9912ce395871b0c4512be257857b096547f63d185c70e421efa8fdc55b23f3201c42351f78faa1f9c73751f3a3e647d670f87d51c3947ce3f191f18fde39c23dec5cb0f7947be24e87a90bda1b2c3e783a90d3147b63d187bb0f7a1bcc31f8622a3d708240208647065a08ba8f4c04d086d200640787ff800e20043ff51e78f4a1d343e685930dfd1df686c877d21f547961ff87d0a3c718ec21a51e18c7a1a0a8efc62b043947761fd87caa3b7082c33582508a7b14dc29e85a4a3b317cc10151d78416197c12842dd814a0b7408451d58c721a028e9c307077547462e284caa39f0bfc1b251cd85aa0942444d1bb1111472e87886e121d947266898be7016a2e523e8c7a50fa1470e20991c2a38f104c104804f0049471628e85a486630c9c19883baa38710f4282843aa3830b5487451bf8b8a1692415c8fd1055158e26884d70ac616928dec649009e10e2126c20b049946ee47e8850814f072c05351b58b7e125c28384c6a357136c8da4843a356210a8dcc20b04a546de3d287cea36b136417451b38f4a095433286690fa146c63348252a35f082c12a51ad83f207f45b351ab921e23428d4c16f02f600928d3c5c50a8946963d285ed0dae1f3a8d1c20b0cd609528d0c5bf0a22131a451c8a3105b23ac41648e991ee23a243fc6f30e612036406887ea33f17041eb919d8f461ef28cdc8fd114146663358252a32f234445fc90f117d230e41288d290d7240c4354807900e230a8c8d19118a546562e584cca32721f447c883aa32307cc5ea47cb8f4a1f2a8c7c6910d75242643e88f912091a2632d867e8d0f1a1c303868891df45944844809901223ba8c6c20d041e0eea8c5c27b056946263d183db0d6e1efa8c3c3e322e146164048823022d20e644b8825920620e2405c80b1049460e44b887b920621ea8c0c417083216928bfc51b0a6545f628d855aa2f71a8c148517985fe45de13d83d3077545d60de85bb03a545ce1e982f7056945c617e8350a2df191421d516d909e236647d88588ffb1ff446c860490ef23c443b4873921e21ca8b5c51d0a8d24064818900a2d322548b3c90f1085212e46b884a921b243c4865165901620fa8b1c1bd016207548b0c11722bf20e4481881e9a27457c68980b315d5457e05880b9167d457634c83b50b49) (ReplayFast.packedGroup 6 0x4e263228438a70f093c8d186d109d14e16332824ea70719848f653818a42055a9bfc25921614df642088bca6f705d419c53798a3a15b21a7c235069d4dde037802490530bf411a882910ee0b1a9bad20b0e6d4dce1d782b0a6e314742a1536f8afe12c29b6c2fd11154d969b284aca6d70f1c2d880b926d3058c0eb53678cbe093a9b2c8b110794d8e157827f0d714d862a38543009a46ca9afc1830e7a0d9a9aec63d0455480605a80ed03d248049adc82310914d6631e804104594ade23d92b6870b4c9c18c8384847f195c11f529b8e6e1cc417f929aa6af1a5c1dd52f780de4bda9aac2cb10ee20a29a9c5e50f994b3629692cca6a34964120433180160294198822ea2bb01bc8ae534f8c321cda9a6c64704554d2e324804f04594d260a082f6a663192499853478dee0c2a9a2c5ed0f9949860229260a68719240279304a683094444991b88667012c3238333045d4cfe0248436a67b1924027843c8d2f1a5c142533b8bda4ce61fd87cca66f053c29453358c32182439b5333865a08ba998c04f0875133e16184cea65f18ec23e88cca573013495c48cd80922332996c4b1112322c4448532b865608ba993c319264d4ca631a8422a64f18cc10f532582fa0ce224cc4990d31222617f8366870b22241c2532382720be2990c099058603ba98fc05f0686090298ec0412637191c117531985fe0fdc1b353178b1215ba98ac3d323154c4e31e847b24354c4606684c8a61f06540ab5307808201a4983530d8c7a08b2985c51d24e94c2601e8094a60f197c31e9305a3720944117889304594c0e324822ea6030ea415a52ff89061a0a97ec2a104594bee2f3856aa5f301ac23d8094899f193c130823e899313242c684cea5ef0b8433291aea2bb0b848ae52f58e2a188a979c86f10514bc644688d2a5df0bfc19a52ed8cd20942975c3070c5d4ba61418622a5cf164c2cd84eaa5cb1ca4393843ca5c716642d184e6a5c3150421e52df8c221ae296ec5ef03e14b6e0508284a4cf196493352d98c72196c3c38680a5af16fc2fd52d5892e1312969c3fb07754b462e087b6a503017c94052cf8b7a15120b8c17102ad481601a9204a59b18c421252cb8bde0fe40f852c980864b1e31d84388d0b1e2c34240a3814603623b6c65b0f0e1db2962c30502ad45ee8bd9080a587125c26352c180d2458a95fc439086e19142a352bd80d2025295dc64125514ae62a088f6a56f01ac48152b58cbe1a0a959c5f103e14ac62f285faa493126c0535247900a2182907c6370d05483633184588cff18dc33f5205894e483a8efc7990de61e5a431c863244946ce3208438a30f1dcc3798798915b164c2cd84e690c722b4431823ea2f742148b7c25f20e5458e16b915d8cca094247dc58911f520b62f1873482cf059c4168006921f19ac22c49038cba116247dc58d09cd23e631f920c91e74604923485f88ce217a478c3cd22c5022602a808891cf082c8d948dd8f524572467c3cf22f5233620992b09197196434148c9882645ba463c20523bd22ce3d1920483a706f40e941e5837e07920f4c1bf03d11ebe3cd87ae8437081410d4221840a088210fc205043d07560de81d483af06f40eb41cf837a073a0e8c1bd03a1109e2058426913b0dc48c341e7837e079a121c207048508f6103823c888f1034223423f840e08fa3e2c79d0f8911262068448909b22744264841913a2102413c89d104d201646788049157233c4554835919e20d2458c8f11165219e4788866904723c4411487d91f221f2432c8f910c92236481888c9007240c401409d92060272457c90311611bc648786f08d1f243c347488f921e223a0a5c90f029522064878880892b23ec24a47fb91f61fea378c8f30de11a3e473868e8c0b23743024587919a161a448c8cb0b0d223e4638586911b23242c34495915e12521cdc891073520a6447839a900722341cd414b9052052a003c803000d1fee3fd8006900b2014003481580c620521b5c41506d548b610492488c5f1e9c91640338c5e00ca912c06324491f3e2f287cea407071c90147bd8f461ef242ec26510b947a620991e8a3c7104c8f151e18cbe478216ec06f05b9055e0e481568dff1e9c37f4285841a0a123e4c7a50f911f363d287cc84a3082c128424f8416093a0f0c1c503c108c61048230845f0824117422b841208aa116c209045910de2098436887b104c21e46998f521a623ddc7a30f751ee63d187b88f6f1e8c3db4459882a1162185c20f061514a620c85288453082411441f1838e07c23dfc7a30f7d10e62098438886b104c21a51b180e646c293bc5ed24ed4a563339294a3af01bc8eb457b87f615ea070c7a501c1468e03b91a2a37b104c8de51898b964622958c4bd08714abe28e856aa55b064401251cd80d2082c8e642b9893e1692159c2b307420ae2955c58d09d549e600d80d6a2f31a4435c48d78c8249e2449c3f722f120fe41f839b11ae2242431c89310c54a0612f9280a553125c26551b184160d848d852a784160d5c334824ea54b125c27242538416094a45cc90311714a8e0178084a543078c101529f9072101a923d20b0b4a054c294453f8a7e491a94ec207058608fa212c40b084909061038240a503081c3279280a5370f5c1dd425580e6082c1b08254888b1934222529981fe009294bc5bd0bf5497e298925f1171)) (q (ReplayFast.packedGroup 6 0x17640f488491046045c054916711a20e74a0e85f4a8431b2c311541d8b4e16a40f081771be150660bb81e0a82b02cc0ea52b3988a0f841ff8d43163e03b46fa85d903d2212441192b30a062c7aa07d23900e21392959c0a9022e2c7a937c75324dd12e620092b283bf12e426085a481bf01140ef80df24c105360a69346a5c311e4a2052538c860aac1165227809a4b82908c6692371475e95b85e708f618ec2b992c90b8a147427651638b8a125c9854ffb9eca40141308ffc9e8b3fec7fe82591ec93d0631f92529e130c7410f4edf8a0a1cd2431c06310c53b1e01d863524213b1600c92269d7f18dc4654eb588fa50522ccc599075646da431c65710c53a0637986229cf716641d587cc9cef18a421145a388e25052041c0831ded04b6023942a81073cf40418ebf1d0204b476d82591d8d04b61d58e770b461b1474083b5074616449e682a3008e3a2473d82f905e61eec17686bf025a484a73dc637054608ac9e68e89008e39ec30886bb0d7a1c8c90985050d0d39ee31b82a304564f347448047241e1a0439186bf0a0a484a73bce810c6e475c32d942d0d0239dc3c393cd009639ea2d1ce810c6e475c2d183a30b320eac2c88f410d221964933920f1d6a39dc3c687cd0f761b6435c86bb05b6141415484e708e64b0a75ac6590d2218dc1d183b104124f34151804b002208ac35d941d28060ce2740ce811e82197c8b182d7003201cca10824e9d031664362944d1d02168c75a847788ee13aa75ace810b46166436284ee9d5f060c0dd4e89809e4f3273dd1d707460ec473b833905464d72041cf3d23ae020c7428f3904c23b6a041cf3d1d12190c1518e7b281e4f34027804b004e011c8eb8e811d0a3abc0298f391e2a3a847a29419021a020c75a4e899d123afa740d43700de3a0275fd1d71d093a267448f389d1f0aa425f80dc9d13099c7634e81825a512a73dd1d71cf63a0476f8f089d033a04a298e889cf7475c73d93cd0012458c75f8e8f0dc23a2275fcf3904d23c1273dcec51d1239ec12f8e809cef3afc73b8e7b04ae3a02764cec928ae3a22769c0c9098d3b16a2a94589d7f3b14131825d1d7d3b1676982591d893c2678482671d893b7e13494509d93516c76f82591d91516e13082671d7d516678482611da5515e73d825b1ced5156134825d1dbd514e13282691ced514674482631d91513632f920ea897072c0e382d5021150ae32182ad0459475ea1581b91e0a512c23d944d1dee01a48eb544d9db6095c77b94471d8d512ea2586370b461664a26809500ca01aca27c8cb09dd513609d8ef6a89706e4a26944b1e09513631b865f01221a0aa25c0411d8e095c76d542b9e7250ac77b5449890a0252a15d4471d8e0994a15544780824f32a22c63724354f3615193cca667191c999525d826e497256fcadf01722bfaa21d16d2421497602484bd245d475e2d1859923ae4974277544182664c22a1fc1c90396082c03b8024a86f0b540379163286d50f60948ef6a8770cac2a354398bbe07a2a1bc5a30b32476c27247dd8fba2c9c5ab87df16b51f763ee8b2d0fee2d7a3eec7e50fba2ca28edc07723b5344e6898abca86b0714a19c1c7040550c611a8dcea8431a4433283ab076218dca109267243e1d441b3542f8eaa15aa224c657089150b63c5926c9067195c41954118c82010c23f9410a85706e478254298c1a1af2a13c41509c92cbe0e481cb0826010c0124ae3965e2adc05c8ae2a84b0e3493354238e2a1bfaa10c20b2839507e0d081baa83b18dc1d8859f0d22499c311878d0f161bfa966c7150f753ad69668eb4a8370044117541988da3c52a0bc691243d50563209410a8271a448db5411897610e2685c7210f752e3e5718b8f0166342a000c45b000122ce2e383d711654d0e33580772685503e196822aa81b02e40ea540b8c8218fc2a14899910a2262a04c7a90d2b1a542d254078a3a1512a02c28105d1500e38e872d0c45175e2ea85d71c31500630986070e6d4ffe2d793fc852701fc08d428f85260e5414753fd879a02c40ea53fb8bae176462953f98b921c849fa53f781ea115427453f587ba1eea9d7c5cf275d4fce0ba833aa7e30f049d953ef9eee429c130907ea7db186439c42eb8eaa17a43e642e785d60ea417353eb8eaa49da9f4d20b0a514f463b493d0a7cf05dc2a253e58bca0ffc8db53e390e60b129f0c669049d4f7e3868322a7bb14940ab53db88aa1cd29ecc58b0add4f5e037824ca7ab466427453d3a52a243c1b253d183420d9a9e7c87d0641127e24f80a6a79b190c116534fa33a18fc9a786bca4ab184c92a53cb8df214a29e4c7a526154f1e445886905194f169de82caa78701cc126486d878e0bf41b98213063e21b414953c18c8608aa9dfc7570f994ef642588789213242419053bb84260a349dcc39906414ede11593b58c8e190c3df53b384e20a429d8c6a70b6e1eba9d7c3dd233921b643e886ca75b1c8c3dd40878c7e021a9d5c49f01e6029a9d4c2330e7a0da29d3c24524814e964028604a7471e649d0c6910c7e1ae29c1c5c107b617941fd919d0f9a46dc3569382a73b031c9ce539f84f60bbc07c86d707fe0ba29cec0bd00494e6e17f8338a7331c849c953978b2a132a9cac6410875203640688bca7270f6c9c8c5c10f754e3e0be8546a71b16f42e08df10e0a37e29c5c885108d) (ReplayFast.packedGroup 6 0x547c62680e128be066436282330972038c164552987e207a2a54c1f318995296a718d03147a2904a5486cb294952a63518d4b04e25394422952d01c21d5462694a91c2553961e7882510d6522414886a7179e02a470083d502ea5372a71c7a52a52313494c94e329ca224aa71c2ff0de2384c2ee83fb1a9603b41f881e9109221dca96875706ca08cc16686c50f954a668d294e2820b041494c552583920c048bb54e3aa5231346a580ed2a4a1b2ca71952aaa5b1f9c70d552b8d8a352c6e083ed19660bdc9c28235215242e4166834710f2212c0f255258bda1f24a9485ed236e0e9c6a58dc119660bdc11a8203099e1f9c70d87530f0e093ca9286e1216154a607086cb28c2538e51e8a41294b1f9c70d94a524dd040633e94e281f7040407d5527844605e419d55259a9632cc17b82352169548e7ff93d721515486422886b10060a2c17d82110669547e07683f1293d5426a2f81992a1209429c3d3d7270d54769f8951b90de20f2a8cc0e30971545ea448bc0aa1b545ca868cdaaa2f0e0c1bb8de2aa2b0d3c1cc82c4a1c32e8ca0a8d5ea1bb43743d690e0aa2701cc12855118e620ce2a87c58903c154361bc8ca2aa170664a1f54b38b8a52ca07ec0fd0049239e12a88e72a1301bc25c5507a5ee239c03981f0aa0b374c6af94ff198d540e11a90a8aa0309bc1dd54a58e4e5292a7fc23529fb0ddc85454fba34a47ca1dac3af07420ed497454f9875e0e8419b40fb81f60092a7bc5b30f5d53d618186fe939f0cdc19c804b0459272e4e589cf0c4553ce1ff94f1a95e09ec083943f23620bb2a77c49d0d3153b61808024a9d72864a74c3771375539e2f8819703e153960e28202a9bf17c4a6f54e38e4e1e42a70c3d322ee46341818622a9bf06a40f854b9a972528aa46c5c5085252342a14349858a0d240f254dd8b9a0782a55c7672955536e2cd84e4a9b30b94a6a82e8a9af012424652e9a31a4ba41dd4c3f87ce0f8c61f530d808e4c32a69c3e529a5094e0378252a9ab01bc8dc54d387c634f2a68c0ed03d1533e0c681e4a99b2fb4a0a8e3ca99735c40768c76a993182c3038770a907520c19e54c7889e121aa62c3bb231a09fc3115427882e509aa61ccc7282a2e02a60d169080d52fe024843ca9731fbca5c54bd8df2188aa5dc5ed0f9152e63f3838d1c3552de8d28d4aa96b01a412654b38852131210dd16d043552c62148548a95f17c420087d082ff05fc0f054ad8da6188aa55c7610c4551f63f78db28d4f1a9ca3e54a981da527aa53c27f093152963cc87930cfa49baa51d4971b6552863f58db0a93f17740f4549d8a0a47faa4cc5cd2931526e3668498a9330f6406a81b503c1525e3f78d8ca92b1b14070549387ca0f8c6ba88931bcd4bf602392fca9230634a47c5dd03cd52362cd84c4a91705f42a454898b764ff2a43c6c5058d5216311947f048e0d92a41c3af056d5206108828ea8ff1d443ad8622a8fb02d414853d182ea0f540f0537b8bce13aa95dc44b0ae10cc60e58330a4030fc490048df88ba237a8bec49725753c262ea917c8c6718cc78446f187f64f42267c3d526f5070602a84ce829707040a5468f8f3e1bc20e1c7a10d1d02760e1809ca2df09948b74495881e1252a38c3cd281950de2f19436a6ef0f5c9bb545d87a25172a29c5ed28a54e362df938ca5c301ac9704e8f82723a3a994c03b265108fe031823ea7630f3c9d8543f8bde51c20a6c3290299489e3229226a7eb1054a1f52c98b9e4fd2487c481259101de03b890ea45b013c916547b8a46188a9dcd3b9051550362dc940ca8f316e494f940ca8ef0f5c0be872f06714ce62f29338a8eb0f0420354738b6a4ff2a0ac5b9282951c61fe810703e151be333856108b151b63948546a5774aec263546b8c461e9c1819176a8d33a9475085a4a597069496551fba3f6079a9adc1e926b60462a33c4eb0b1a17eaa32c0e303d1518e24b85cb23121adc8ca84cb0566191402791c30e5e08baa30c5f108021f329c7c729271d517e0cc83f906c54dde39187b8813f0b94174809f26ed4dce1e99373066d51762dd81d4a8a71b443a987c8a89703b441b883d104a459c4398823112e079408b84070dca0d0c166538d892e141c26552b3a8964e349598df50bca0ffc2008c4507c20e748ce94531bf1516e27e8116a8a7350c58f80ed0bf613c428381fd1bde2f1c3509456a8974acc6fa85e507fe350c2008c45163e03b41f0858b0b4e170c2df85c1178e37bc6fc80b307a2075441b916703d207942ee81831be615bc3aa87e71bed4e369598df507fe350c2008c45163e03b41f0869b289637bca2985a70b7a170c2e08df1178e37e405983d103aa20dc4209167121607a43d785dd0e021c349c68df31b0a37dc1c694598eaa1e4aa29d2b31bea514ca258def0d360ffc6a18401188a2c7c07683e128a2515e2dc80b328ab045c40e881f22ce22bc9b781e8a8a74acc6fa85e509e217eaa28c1fd178d512e9598df50bca50de2df85070bf5503ea0784eaa83b013429f9394a5672c7c20083ab073a1e942f994370bda507495984f109f637bc24b85cd2586132c0f086410a7e05cc21d543788024762a0ec401188a0f841ff8d43163e03b42ec81e91092208c4228825073a045ca0e8bc727fe02cc67d8def0fda37e4a15c6b70f7950762008c4507c20ffc6a18b1f01da))) (q (q (ReplayFast.packedGroup 6 0x35cc1fd86f10eae0f94732836706ca06641198c7901da547c4248877059a1b148ee48e79aaa239c4f391738e464b224f3c8e702ea0f54a698d550fde39c46f28d7313ce347c1e0827122e607cc63c80ed2afe207443481170dd64eca8b9c0a9016a07842e68e4a93cf1fbc6b98de502ea0f54a69838d29ba54bc72581f318f203b48b9869b0d72184434889e70e523964a2a80a903c216248db83a7066a0a8c66e9561049e53f24f3c17507aa4fcc4f382ad2a1d45ce3f7817507aa5374725810b1ae607cc63c80ed09fa3794a69838d28961ca472c91730152045ca2a881d10461b748b3887311360b2c0f282cd072a54e28b9c3d503c245cc2c49428a8972a6c54b84cf2a4e0ebc180917305ee3374ab080c106ee0094854806f1ffd279e6f284cf27e60e9c15187d119ba4f844f35429aa5e2a6c54b8de5075e0ea413f833524de0a543e88cdd270a279eab094fc91cf534c6aa88e70e460f5c4f38de717fe35d4a148d2101624ddc3dd869b2a3a559aa14cbff07861c8c8c48e4d282a209444b9413880e29ae1bb8cde93cf239c1eb8d550e460e343f7956f02164ddc3dd85890b22172c4f38a6b02da05e410180e10802537c348918d285203f2535c33b0672190c1d394130d79279e4738d550e460f5c3dd85cb0b4e16449bb838d0fde55bc08586b30d5a279c101815901c2518420094df0cc21d348c680e30c4625dc53583c32ae6074a4f3d3770d5a1acc39183d70f76162419d833904120a8c1d387cd24de4f844f38a1929d6540c4dd48e79aaa1fbc0858e7128960bd43f7838d0216080c6f285f10802239cab094fd19b9512e3f78d7317fa0f0c54d8a971bca534ca3d80a92a0e05b40bc95052896518c63c5507871a042ca97820315362a5c07094610d9649baa3dd4d30fde37946b98bfd07862a6c54b810b2a0e05b40bc9505106e459ca318c7901da512cabf951f03d20794059826f1cca174c0c18e4b22e6514c3aa856f0d5e1ad4a3d54638802518aa83c7ef15362a5c1c6810b2a5e080c070946124de09fc3489172aa0b05640be81d30b6a39626aad50705fe35541c3817507aa0cd43f795050b9e078409693aeaa0f560ca835587889a121aac1d1a52b05561614194eea9b7536c2b655839aaa05d41ea94d31bb6173c0f081f3015222cc9d7869b0fea378c6b88c772996395ca2a8e4929ba34741e082712b064ecaa2ac4fd0b625152ac1d57f10d156062258486aaff459c076957d869216040f44d559aaa541c0858203070e0bfc0cc945f01c2558e8ae84b8a92746048f64d559aaa558c3f78d55292655ac45991a51bce2ffc6908e5b07c60f0c203883928e555ee1ff86d305ca19a4a57557982b205f40e981cf0b6a02c468b54939aaa558ca499574aac746946f383791cdd524e1e987ef2ade35546ed942b021650cc8d2936787863934a4990e1a53e50526edc7ef2a0935563f794d326ce376c1b79569112a35545e090e117fd35569b394d30fde376c1b79569112e2094a8288b31aaa3484a398e5a9bb7534ca8294e31bb655d2a71c7f51ae1376e1eb8ddb107a21bc3fa8d1d01624fc434d86a50f7a39226edc8b329c6376c1bc8d1d28e6395a6edccf728e6376aa71c3c32ad222543fa9578a1c32e8ca718b809aab534c1b795691136208c44b88250786558c64690e119d602c4a3981cf1aca0564abd8d55052714041495563a9a60dbcab48897104a558cab3c5cb0b8e559aab1c3c329a60dbcab4889710d6209444a83d72afa538c67b80b128e64eccab18ddaa9c7534c08594e3040555f61eb8c87016209c4a3982912ac6333aa71c873046a06bc25c80e329c5558e34d9562aaf306f468e947327fa09c472b857d2af152063df833b0d365202abcd579111555ee39794b0aaf30beca3b5577880217c4473d38511ce52ba9b3d3672a0f1fd4737536787a61fbc9b3836f2a0a50aca839574a6cf4d9cabac7f517f555ce27e955b81664582a83c3c329a6101c44b88250fea556aa82c7f51cd94d9e1e194d30fde042ca8682f7080e080c44b80e10be210044129507282a541485487f526ce55846f1546381fa537a9b3d50d05ee0f0c8c4872f28c602a40ea85b51aca395c6ed8ccf046a19d4854936721b5518e17b9462aae30ea415b556f8f4a1e8c738556da866224aab5d1a51ce155a6203947507862e4aab3c3c3299a5054a398d10aacb0f0ca0a55638e5e1efaab0ccdd046a35caaafc5b503a9538e16694e30d8a1cf4a57555d835e50faaadcbfb282a3922aaccc8d01da303aaabc1a7037555260859548aaab112c274555383060d8aaa8c2110675553e10794ecaa8b5514101554d86ee2852aa5c19b287d5526a858202a72f16249cb54f38dae53caaa3c7d91ae955160e383f903320d9ca3f95438f5209fc1dd54d187a608943938336869306fc8b388730692222a956c5df29a1065e0cb92acaa83019404a553f8eae4d12a9ec6a304e20a32a9dc8770599537606a94dcaa730d0c203553783660ceaa9ad24f03c154ce38c8338aa630f4c1dd8335044648aaa97c2250e4e0ceaa95c5ed236d46168c28848aa2f33aca448ba28207545c67b40fd820603f2a8ac7eb1ae145a60c685dd080e45a40f354e3910221cc11a83772a29528e0858202a5331fbca5191f329724a64a718d030d4652dc17f86f11c2609c4a72884510ea) (ReplayFast.packedGroup 6 0x32cc6a583871b8208d41e9832d05620ea4194cff9215d0ab624f86d5004a0924176409f82fe027c1568fb90652239c0bf87a32a4a09ec51e8a4107a6042c10191772a4e03ec9b390b729be539c19d95ab05460a84053858d0f7d4d9e4738a3d14824f5c0bf517782fe1e8c0e38a410e461cb485b89e729e142de1928e1a9f73565404f4327835245ba156c10b074e0ab410183fd2b290ab61e985cf02ea07841508334849706749d3409f91ce28f4520824b02fe1e8c156952504f6042c85b8e1b013e4d9ca93820301f60b8c7dc8324813f239c0bf824b055a42dc70d8a3d14821e8ca92827b07a61cb419381c50b9e05d4a5c81e1013e279c1924327947a09ec0bf87a307a6042c101943322ee0c9c15886ad0f623abc19250b7947a29043d1952504f6042c39193672a4e080c07d90b705d10ab6125817f07a6042c1d383fd05593abe3d1946101c217c43309492849754ec4738cb31a96092c7578dc12acf08d4857553b874e05fc1e9810b2a760fe4156c2030b9e05d40f08335055a4ebaa9dc17f28ae0e9c08588e71966352c6e082352a76559c3918e1b0cea0dec86d92712151559e1e9942b1c024b2419b8bcf055a02cc7e9553ba75e4ddc101832f9c361004192c7db1c3d0a7e3d183d30b9e4b249d7832f064a0a7c0f04f6d9eda096c7bc5531887a4cf402482aea9730f4c111956686530f4ca1587a3038a173c96493af0d5a0aa447c832903c152d633286d8a94b42a416190dea8d717b48db87cd0d9652aaa32c6d12805515e1e9872d0d661ee29ebc3d30e464ddc35986ad05460cdc18187990c46196c3c95229849e4e14a5a865f1f1e437c13490fe8edf196c914876ea42313f4a2b48658166074223bc47709dd20862b88069242109ae1e8941482ff05fc13583ff23e509ae186953b2972239c0bf93d719661004085820311ce05fc9eb953b02160c3494c8df51a960fec6e082352156100462680ed074e0f4c90381751c020cd427b821102322084432867704d545d61e89174a7af239c70f87d52a754d06291874f0e3253d2903c3d302ea53720bfd4fb02fd42de0e3943f0d9e1b540d4952f28d542ae085807f253237d2800c5dd28c93ee60e3827b0f4a55ec449934129aa01cc25c4ecd85fe0d8a0bfc17f2a760c34a5c4e81883a4472485c2351ef10cc648587ae82ff5654473817f0497352c51e8a4107a6042c65995971d9a0bfc7dc8c4d040603b40e28175099e550c19a8225066201cc1258e8106cd0cc6128865f2b720cc4ad74fb9ab1e0bfc128866903320d9a766cd4b1966093c12693d70cbe01ccad780ed25ba31320bfc8e72b2a05fc6e08eaf85fe0d8c520810b196606b4ad69599040606740c981c52a6105fe4738d4b2b2a0f4c0858cb3046a3ee4626820301da05d47fe94dd204605fc03680651d5e413a0bfcecd1da20f4c903923907760abc0bf83271c164cf485b852d21553ee64738cb31a9608d4aca90a906f6386c1f58fb9200145be07e92dca00342e4a3083471c3e413c3a5819b1c253ee6aca88e71d9a28f452083d31f72550ca68926f23e53ee64738cb32a76042c7dc87870cb642dc3d690b30c6e1a0ca5291f29f7342a4858916f064e1e627b2cf651f72044c80055a587a65692ad7cf652b5e3ffaadcce7f1dda09a477e5597a96a01a417f9596ab1f01bcac755b79eca3d6c0878f88ab6b1cc419b55b3892e13baad8c5a109dd56be1349004ab5b56b4776433186620422ad6ced104ba39faad5c3d306760ce411194ecab53112cad3c5e709c956461d782aea54f03b46264ff99a964a9c12693d71b8201cc1c68e1b2a8a384c3a19591189a03b40c68ff8a9b7179ca6d55a5844a18e419b5563a362558aad1c681242a196c3e555a180ca02540058108ab3f14a42d2559d8e7a1e4aacdc5ed28a650848db559985fe517aacbc2510cd206b41b354ef84fe53baacac10b05ed564e3e98e1aab2309349eb958f80e64b72ac6c2ff0eae0d92a9dc8e71c393ba607692ad0d9254ec42442dd9dd23ffc16e83baaa630f4c1dd953102f248aaac5d38527c21f2aac4c06925d9560e03491b886a74e2c1a955799fa63e2c0869002aae72384ab7c45b0cf1279e1ff89e6aadb1d5ca305567819e0aba0bfc5c902fd54e69c29538aac322b42b65545a7c2468c12680730ae154e68d193d709d1518e17f94d111261e9ca31550faac23792a83c0e129be1b1407182caaa0b1da43e854fd8306079a9e2c6c927894d9e0ba83d726cd53861e183c1172552061eb942a91cf1f8c473547b87864382a31c2ff11260fdc3d49484a8971ca40be833aa7e351cc72c518980f606ea6aac7df1cd9239e6aa88e727e21c8c8c492c9234a34841e083d70e460e345ff80b12896379c17f8339066e55e4108883d10de0a3c34d87b8a8970e3439191a51a422ffca25889707c629acab4544b81620f041eb882510d6559cabc9480a3134fc41eb8d550e460e348c4817526cf173c9f981e1055a1efa8c4cd5511ce4fc48d287ef2ade042c5ff91892ada379a8c4c72323120f5c3dd859114d64d9a9f8c7ef1ce2469447349e78da61b34a7048e79aaa0e343f7810b11ce0bfc4f3872307ae51dc2678339066e0564104942915462ffc6ba8e5b078616d40e9883d10de4ddc3dd869b0c86172c72680b327e2551469054298eae493c3dd49e79ce2)) (q (ReplayFast.packedGroup 6 0x16ec1e8833128b9273e15a82b1008e4c6a473c01d001e0362389c047008a0cd2388cd0301622f3a2fec7130bfa1c42192c3c1051907ae36694ac813f1a4c277407d91ce53ec04f807d25921c8c70d91a50649027e085807d0406557404f810b11ce340c5e780b1148201f410183fd29f60f5c3d181c7231a0be40f5809f11ce01f4a7d8dc102160be46598d03179e02c410183fd07ae1e8c0e3918d139e386c1bd8fcf01ba1f6c91e8e1e939f0ff41eb8723238a273a0f5c2ff03d6498ca019500ab873e243768f8cab670f5cacb87be83d70bfc1238ecd06ca07ac33082e69f873f341a18fc2aa5b177c1fa81e6a57b00f495e543987ea50e2a1fcddb2a594ca622d9328853f0a7c176528f838e1e9494780e0939f273c19b863d0f31041e2f88107287e125c36b927709d656cc2829294ab830f8c20354fba9f601f2adfc63d0c720ceaadec44b2ac3179cab053d5a7aa0b9aaddc6190c221dc2adbc429234d565603982e6ab270a0424f557b893a4c2aa90d38b0699545632186baa9cb1d2c3e2548785fe1c9c38c9484a4c71ea493154658d9e1b54311540f84de0ba28e2c3af1ff3041ca1f8fd100e60b8a7e8c2e905c6199633291b89ecb0f5c9d64d559bb654b470e490b8b8a471234cd40f1ae51a5e7fc8b93016634420b3c7d9179d02960528696823347dc6aa409da31a027208ad5b71eca04340888fd0813b173c0e293af1d5e1a44070407d92161a642e781cd013e0f5c08c830d0216239c0ba81f3070e352c6818a3b147e370465982f103c2313413883eb046a02a407682c510ea21e4425880b255a07940f48115022e387c0c481850afe01f42789387013a059c81146999216042c08c820311ce06bc6a5838d1c360e1c6e08cb3046a0fac04f8d0304e22f3c05883cd07ae042c459957b1c1621cca3982c7058a20f436280e310de03849d98e1f0bde4b7434d874107521ee43de919d01ba1a6291ec5cb0f7a1aac7574ff9816248f2485c90b03e63fe2a07d5151a9535567388d551c3942ae69087d91a053fe608c809f11ce0e1c6a58d031c3a31346e08cb304e203b41f88235058a21d435194e49217042c08c8203281e100404f830d11ce0e1c0dc8ff91a9638746e082f1196642ac485540f8232239c1c68e1f2b2638729e8c5250b494a661199486899f190c19b4327816a515208cc32707aa071426787a50232173c9d79299080203848c686911d5d4a6608c832725924ebc45984cf277e239c5208a3d1c1617b48bb9298a77f173c9e852999a9631341f880ed0d36042c05494551c02125c25f940e8233239c08c518987f64efa353c3350c8e0ce208cc32703e6352c1938c4d07e203b404f8d031c3a1a8c138830d021605d494c94e51bea207c422850103ca04640c19188899f1a9c26788e7064e4b2439187db1c351a9e4738e1e899f133c0f98326899f027c193959528ca548435384cf11ce3132267c1bf04e2239c2678e1d1c3e0bec3cd83cf2b324ab2353c7010d4d54866818d1f0fb23482353c32707aa027c47381751c3a352c6818e1f0f360f3c13883f30d4e38042e681f303c2313405481bf2a424ab29e2c0ed278956ae2db86a10f5d4f169e292acab33212c1cd5597866e190c4e754cd8aee1eba193c3272b31233e33384e4864f565419383d7119e22cc3dc87bb0d36172ca669596aa035404ad554cd879a02c413894cd2b73546c1484327864e5662ad7c643231d0c9e4738326847308ec11c93a4ab570f3419b833904220564a7881ceaaa30564aa84327837a233c04f8e1d1a96340c3cd83cf291202c41388837107a21bc1458211067605e40b695ab066e0e7451e8a4102160c9aad5c2fb05fe222c1f58dc0919f233caccc8e7179d233e46795992b2d42de73790b6ab3302c41e6872f07ae239c6a58e0b28e620f443793b30d361a943de8e00ab2f027c4738d02ab2b239c6a54699947a29042c684ef0d323fc43339402a7e352249f855479a96551c6b948cf813e239c70e8d4b119e340aac7c6a51fd54ec61f986c90595241e2e284c48d4f0f3c9d889070d4d55fe1f583f31bcd55ee4348837079a02c4a6682910d361ef2aafd1672afe4ab46f354cd879a51cca66553b8e86146c0c6855a9003200404248cf84e202c4a44883d10de233aa78d51b0515537e39e8796a97306a419a548184ca42c2198c841066151961f883f318f53e0e68f80b117f93dee5ff80b11a413dae7bd8f6b04ca3e0a41fc1bd107d50ce2ce858f0a894f8e41e886f051d4f5e41e80b104e221bc14553a79046046a737c7f50fc639ba9bfc5f123014d9e3a192398a3647ee2ee91faa2ef1b2ca324327864e080a839d15f02353ee61e1955e9edb48e40049230853f4664277409f91ce027a0bfc17f210a4dfc7c6424d81c6045a0bfcf6d04c2099c839409f849a027c0bf838d1c36042caae8203038a0a7c1ff8324849b042c17b824c8653112c2b6424d82fe027c6a583d3070e06d46e083eb29023804126869b0652173c0f981e1189a02a40769455065f22cc70543299966352c1c68dc1046a042c101832f065109366598d4b013e0e1c6e0823507d606d40bf83d31c02093427e85cf03e607843df8c4d01520cb407682b1022e09bc9f1881c849b32cc6a583871b8208d40da810b1f720ca41e983a707520cf415a822301b2004c12690ae9f73) (q (ReplayFast.packedGroup 6 0x80c5c08cb300fa325c17d810b07fa0be4a808ca307c60dc4a3a88971ff2220aa8cd48924dd545e3f18bfea913172ca445505aa0a1f12a83c7210f25541636282ecaa03542c17d54f381c20b6ca69c199097149863809260a9471d6c97a414b82b6052aa4ad41509fa458217dc2fb29455226358940d8e3e1eda9e7c3fb2a094bd62e587bd0f761aac35892f4a78b0fc49e252f382c61c241914ee78cba188a17dc2fb190d3ace39087988627146c298430f8e421eda17dc07d02160bd4187831317622e8c5e7827107ca3b9ca3a82fb112a202c43980e31d653b9e1bf837117f655b45e042fb979e0f94138807d17620f1c7738eeb28ea225444b887311160bf45e081992a320bea189c07d0626325a930c69b0f6d45c63fa8db08627323418783131016038c8b883e5196545c6138888310ea3acea4a82ca910702c441293cf0afa4ff2405c1af09710c4e187810b05ea50fc13880b1079a071c07086c506260f941f58a3d1b823acca0a8e01247a0e7c0cc945f097208cc07182c910ea21e4435880b11053ace18983e507d6370413880b1079a20f4411886f11070a4437581992a32045a189d4610e7a0384362827101620f340de831327fa073c2be93cf10ea220c44b82cb01c612e40c1819924c2101c8b88dc0862709c42008837107a21cc437950705163acc18b83131dd6222a187c07d061e49e66c690298fc636d2187d43f008a40a4187949104e202c41b792f327fa15f49e79278a5e752441b7882524f3225ca3a8cb2808b0114814cbff0fc62f3a022c045061f352c3f18d74808b02c40de810b05ea09c4a4894d30b96522481480451d2e0c3c7e75029a92209c405881bd078e51cc9fe81cf0aee15f49e78911112e50348149261862e0c44979828aa0535244a3a8e1f216e1b243e287212b39011605881bd078e01f4085883d104a21bc44b829105161a6c3db90b70e4201147598163062e51d47054eb3a0523acc1874045808a49e493054d3a92209c405881bd078e042c06e8e971f9e0c3ca0a8e01292f1f8c726430f878e0c3aa48c3e507e6387aa44c27101620f1c2e587bd0f761a6c148887122ca51cca068721216d503672d87e31c154fc69d9951b28194f7eabf8d3d07de35d29e7c3cd037a20944358803039e4e2e189828aa48f018c923823ea68f2254a3a531d85262fca947c3fb2a7d055637d815485f709c41f282c5100608cc17d945e85bf52846c640a585be0292187c837107a222c4378399061e0a2a7fcc26f1ff1437618283baa1570ac402390958c7a08ba7eec7170c5d1d063518740859b010411742c9859a0e5c164489d8eba06842a691db0ae104660d085e72411040ea1f810300fa042c08c820307be53cc8f94899913222727e8c16327bd3e0e392871703d50c8643d832082cf18e439c411982060ef403e810b29f604646d98d731bca543c70e83eb080e225417b81669133226420341198206042c10183bd073a0bdc08c46998e4a1e6208cc07d1f064c0ca7d82fd02321c04aae90a9046a551c6a5869928c2534c2038787112e436c43d825b06413e0ea7d8d811a5a540411a958b21513bb61e485b502c6074a1a7cfcf0e764202149c3ed2921059e1f58eeb2a46038c9144103a87e040c03e810b069e080ca7d816717fa379470e83c307c6101c44b889b104a208ca0a8e4b1dda347c7c193f1039e0564a5882931c653bb603e909482cf01f4a7d810b04060d3c081928f1fa2460c776807d2156084c0b380b10e821eb47ee4fd1a1ba4f047e89496a51f01f40858203069e425684a91f323070ff494780e128c20b6c37d84b903220c2a84ac27b07fa3fe27eecfdd0e764252736c15106151d0605893e329110d3e081807d0216080ca7d91831b6635cc5fe8de51c3a0bf41f583c3080e2254440834f0e7a518473887410f2639b28c1d18326071fbc6e0518380fa042c101810305ee0462776c07d2a0120fe0279302823353ec37b823521524f84127865f2aee1e4408c46f78fde352a18fc83b10fa0c7a1a8c18d0bba0d449c581e682ab003418541038e0205540818c8719ba20fc5c0410382aa1c040818cf71bca20fc5e0410380fa05549a681030e02042c10194fb0dee36cc68f8e1d05fa084c1e383e3139f101c8c183208def01f4a7d87011dda3f4437b816707960bf44e790aa9fa3420410987ef1a05273e10989cf29113bb603e8db3176233c441fc0b10d460cc2081c1550e0201f4085883f05e253ecaae90a92a1e3bb40818dc1104a534c44b95689ddb01f411a8d2d05fa3bb241fc07d192e321c6468cdd19462e0417e8271079e52241f5879b107d3bb61e58ceb2a2e084c4e7d3cf1075055603e810b04064c744e7807d1dda325c6518cb306e2042c0aa4eed80fa53ec0858155139f47cc37bc3fd251e17c4070934702a20b6c0f8415587fa09ec0e389cf1dda18fc1dd86f7029a4d1c0aa81510e72003400a931b1fa206ec15780952b6e48c298ec10b05ee4c72aaed3e1049e197c30986070f2e1cca0b3c16717fd54066da87d91b194c7608582032a024c74a1fccb30fde337298ec07d29f647ccac594612152543ca1f878721b6098412d8f87263a4202a80c10b040610048f954fba9f636041be8dc0a9f70dcc1bb8d8ca45308d41b982fd1ffe3b9c85492290582222aa56d1930645471639286228663) (ReplayFast.packedGroup 6 0x6e402280e102160bec17c807d014a551c27084e30cde05fc9e0873b245a465434bc6971f9a3d6c1308fd48cdf1a1c93d95a285c30114a3087672ada03841fd80a50cde1bec1cf81992a12517c17084b88df7071c3d2918d247919be08582fb05f201f434b80dd1f9e55741c1837d1b610d461f6837305fa0d420a8c1510df50296085820305f601f4022840101c251840e3810b05f21e9443d8103101606e41c7878b25ee02940bf866f10d921eeae7804490db0f7c91a46fb8df60c2a3a0c3ed06a119be00682288bdf1b9c3d6910087330f241cc449f842632ca1ccc5b526d10d3e0de81bf16e10b762e3854280f31ca4992404580fa01146da8cdf069e31ec70f83bf07ce0df4203889711362094457882323e6127cabf8e4d09fa50545ff92c905ba39bc13d93af0d5a1a6c964863f0b9e55fc72683db153e2a8c66f92cd0c4617bc05481e1073205cc0b581a9020a01e22f7c11b095e01ec03f841b1c6a113433d848885bb337c03e8db51c3e0df41df8c7b07ce101c44b8825282a2ffc2e783db0f46226c411889522ce042c6ba82f701da516c0f280a9030607841cc81b504de0ebc1d482dd2abd127e03e8db506fa0efc203889710f621ac6908213093e4b249d787010d364eea2edc3d929b90d3e0f9807d008a36d466f8e1f06fa0efc1a78bff23e655fc7269415104a225c20394911106542c6ba434f83e601f40228db519be3484109810b1ef62ffc3a08e711c3e0be41be90b7093e220c1c5834e893f2ffc7bd807d1b6a34841e3956928f2225c726886b10f6172c14792612771115e13d83f7071651fc12382e506d20aa40d481e0808b01f40229278864306e424442d3816641cca0a42498c721ee2022c7e3008901e613d93af0b9e0f6c15481e1093e05cc0b581b3004a092403c42ad88a615c2022c0450216290451e8cb3216e47ccabf83db1a16380470584fd0bb6173c96493af259a1c7c34d86ad0c460c8413d81f3189a0fd42ef82ad2a620e64054945501c61b5417482e707ee19ac32f866927aa145c24481b90f2d0ab6626827b147a2904964871f275e1ab42e792cd0c460f6cabf82a903c206d40b9816b0352489c0d982ad26b601fc6fa867b0912199c3cb42ad947a2904071849f055a0094169807988ae01e21ccc1e106660aba1cac25b1f490c863808e0109fa32cc6a5949103e631342ef93c5255a03b47748395073221149ad825904ba0c822edc0452afe380427e83db1a16382c0858bcf037a0f24a0a80b302c620dc41e8841121a208c08b80e30cde09ec10185b10f3a0ff49018e130bb6146c2c3848f0bde542c14f8dc10d8a1c461f794e48cdf380427e8bcf01660f24a0a883d1046045c071883719661e740858d4b292a0bdca4886c92aba370411a9229036a19ba338c0ed26b519be818938520450c461f992ac84eb1c04aed40458fc601120c4d34d27821ee2022d0b700fa49e4022879d00fa042c51d8a3f19660be468191f304260f1c1ee92c9275e342c9a6869b1c163b0c0f98c4d07ea0c44a7d8dc121020bf40d781b50f1a1e249e3904d203a4214846827304ea06140c481650cde19c43a393a4862307cc62693af0d364b2438a871f07ba173c6818a3d14821c441fb838b21020c4405480b503c238040d494a286230fd476183c7147a29043ce8fc9051e0764434901d22ce51941889439278e038ca0747119a06352c13893c52951011685b807d24f21f5417d807d0216011470e8bcf29f60be468187111b82084c17e95491c161c842e387b70d364f044368fc902b203742618548aa930f240b1831f28e50116aa48044a947528c97a93df848e0da2022d0b700fa49e43ea8e1d05f61e7402293df179e340c6a58dc1037a0f2436482711051579617e95da808b340c1c58044abc70d2c0f355e18e9e148c2b5553d8b924c2a882c41d2209533629281570766169290bc667242d4d5613883c7100521e61e587ae862b033c0f042cb8d4609c41e7879b037e4d54165887510f221ac480884b2a7a07a418a94ccaba3482c39c52cd87b64b32ae5c371298156de8c683db152d530e1ed83ba85f756dc8d282faa85706b425c42fb8216080c17d942b07b650faa15ccb3191a0f945c0807d192e0f24adb82fb0fde3374a1594c3104a572c44b95d1194522661b88898ab9755b40cc84b901c6572aaefc6f71ae54c0e9818de4abbb190c35c55db879252b477654959a96313470080ed2929576600e80170211575e35686b329553abe20087a5038e4634757919cab9720f441187f52b963922aeac7552411574e3f78bfcaba30dc420355cfaada3552ae6c3c929293abe3568eaeab9702cca2d536d87d64db2923c5ed0c4652ac36887d085bb0b741b1519387923bb48c98fd08dfb1bf4292830a86ff0dfc6c692471b010dfeae5924706fd572e70d83751b8157261838364a55716249555187a30e1e5aae3c3b10c5d52560599494a9cb176ca7255c58d361c043d755b799661f8c66f559d8896122a4e7c2fd06e2273aabfc3db285520e641c8eecaabb0fe403e8bcf1b1a38041e480b3282a13f441e8823022e038c96ec19925b9551e26e92dcaa7f1d743cb4d0b8b8e342a126c4fd049952b60b194acaa0300f406c5475860a0d9a17dc2fb190d491e1b883791b613fe6206924686ff0dfc6f1488387c60fa46f342fb8216))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc2d48bf0a4f737141498e16a4f344ac89c84671f45499e2f6938725da0fec3e852618c8210d291ec641297d1d861fd87612b9148d60bc8050a45b01ac914c0410129424642181e696d702d40588b6aa0fb0d0c1c25075808255027bac7a505fe4b4a7b7d4c910fd3dae7ba8f931ede096c1338f6a9f273dd4134825f1ed53dbe7b7826120e93dd67ba8f9304ae098c7b54f93a17a09647c94f75a12241f412e8f7481fb05e40b680fca4234844914825b04ce3e02914cf7304c241ea908d09d1f52096486551c58c8a1cc28cac3d300920134a414f879f0e42a485882691ef13e1e8ca8f8d04be3e1a8cac26104ba436a8c1c16d02f204128b8c30102da055a7e1cfc31f9d42360598b8ca10b35241498d34a09b0a4c58650238a3a4c2c268856c9ff716b42d58e049f4b4634a7683ba9ef7184c30387309d8708241078ec29dd316342724ec38c42183cada4e718b3613ba66bc3390de6333e3539510994717542ab4c8d991a17b41ed82e128a649bc31187cd259a1c541d38c978b161bfa646c6ad23dd303e7768899a4ca0a4a0ccc3f1037e0662440c717238921d624b80cd0a12474237dc4010df5202e2e385ed23de1edc8ce84b3073a1b448db430f8b8e0c3a3b3c0b90d4a4f8ca3844e1a8a617b427086ab23dd1bde2ef9167121a21cc0f387c5058e060c9d4469787d20f9c63d44e1a5ea54641ce87cc87df02e435293f0871f0a4c6d64151838e05440f84087a592021c9d743278c7e1af217dc21320390af62e384b30f750a1628492c28493058c18f8eec84531c24aed4199a2ce220444581e5057a0d320aac6c90bbe06fc17e83ef0f3a4d541388911108a21d43e295e3058d011603e804504520fec1aa810b07fe0bdc1ce80a50bda05541c78ec301c63554a9192c9275e18fc124819921b64854340865b0f9109264058cb2831318fc9f686b882ab011411483ff07f6514c12785ed02160bdc05281c50f4a05542e792c90e2a460438f81890f121e343e486cb0c46082444189b88313055405292c90e3e071402285ed0f4a173c8c08715275e514c11483fb06aa042c1ff82f70492062435686970c461d9c7ff4189808a08a41fd835502160ffc17b9453049e42a40528155275e1a6c964871f038a17b43d285cf23021c5439083e1073a09240c49081050a066412c90db1f0e1e1c907847b0f92226476f9288850b303c4dc9559190e333c97a8327198d0556022824904520ffc1fd9453049e0a14a1f810b07fe0bdc1fd82fb260606e40d78f79209e01fc27087ef18f2055471944e187f64c0c62692b302ab06340aa875525750a16022822907f60d5408583ff05ee3dea114c285191a53ec02287a5014a071411483d9231a092408591a50bda0bdcac591b70f9a1b2c3688e711ef60e3c3c581b909c21bda646c0a504520f6477442858452092405280451966303c64b83bf07ce0a146518371080e22548b3829319ae0bac405c7f519b50a1665989bb0f4a07141ec918d0fde33749d786b328d508a6085824905f2202c052828507ba50fca7d8045234a17b4ac587cd1ef60e3c3c588830452002c004804102121bde37b8ffa9017029414283dd008a17b48c48d54859706741228368850b3ba402287a5014a07148c6810b05f209248d285ed2b1646dc3e686c50d961b44738828504520b2ca7d8f7b10160e3a165cc0f192e321caac8c8d05963372142c00b001a0a1491a4f7b85f642a2774c0450f4a02940e2918d0bda46dc3e691890d961b447388d549d8b18dc31f87909ce307147384ec384923ffca6587f5254e352a738c5cf2925393631b918e8d2f576434b862285970fc416548998f4a57642f694530f924604a10415182a20eea3b3c99b01da278a37bd5df01da31343f78c7886bb1b8436e901286af006c182935686ab53ec6518c9706e232ca17dd3032a1e1bdc3f782351965027620081c50f4a0f7404e424983e602920aace130fde39920a8c35d02a1040e1f18898814b042c10182fb06ae01f405280450f4a042c0e3946101c2100433081032ac635543d583db2b6e09240aa838f06aa220c3b095430ece0044113862282ab1e9420081c70f5656dc1ed946101c2558c0aa94fb2152066486d4249ab46499c124419984b609848408f8700821d9a0aad57f07b60384a30819928be12e41d78e4d0562499c0aa4e4d87b61d9c00880472bae0ad23b3d31b045e190c3dc415582fe0abc01e92308207011407094610cc210040e382fb06ae01f405287a52ada53ec3b381030f560f6c17095b702aa4364405c78b1105040e02282fb01c25184ab683570206202c3c581b909c31374271848b09c238cc3f78df4910706e40bf415582aa506c93744e180fe3e2a0aac6092a8605541174357808a042c1ab84e105ed21ee8c094bd0b490d5e0858357040521b61f880ed24211a5e762801f02110d5e052804502160bdca79835689c3080c07082db10150d5e03e810307b6460a170c6b30e3e1ee2052c10b04060bec03e82e129f6042c17c80a5008a518407086610ece1a5c1c790a906ae1384436469785f601f486c878b037205fc39d822b29121a5a436d08126ba08a402090db04c23e1a3b3c40123725354a7342e182160b84101466fa69a4f043db44e18426340c1acc7f51a390d5e8b88d8c85c301141fd94612ada0b84405835706b2) (ReplayFast.packedGroup 6 0x1e2c3c38839036656fc2a48da906fa15245a585012136443418e903690731e2c31b863b01be32fc6cb8d9902721fe47169257212607f40d988391b72368c5a08be90a02058c81b4db989ea441241cccbf0f1610161be83771b061f8c3ab902082731e1c3c5863d0c6e18ec06f8cbf1b2e366471e8139027e0bdc65f863d0f161e1c3f187f91c5a10148d290931b7207e441c83e71901424e31e878b0f0e54da41cc3bf03fa101c41c8c04880b0df41bb90210eae54dc6c1413989e21f8c8498fcb06fa0ddc20290210eae360c19d94f907a64fcc0ac82b7178a02a409c85b503a62c6c41e807f274d424e3f1909321cf46949a45093a0423e5403f814116c140861be83771b7257a46f64e3d8f0e1e2c31e86370c76037c65f8d971b32189471e87e320424d2417791a51cc2424c5b0807f1f29424e1be944b1b713e5626c8f94a0433f2c1be93490eea0bbc810807f1f363ebc7b992231b4d4086584944b16953f2e884910708c23e4271ec7870c7632fc09f82f7217e1f8c8d28e609c5b01145ac4dcd84f618dc31e92e109b2552415b4da7807608826ccc2f90ff2080468f4d978f0e1e2c31b863b01be18f46cb833b050e32fc6cc82f902760804adb4d9983664f126cbc78b0c7a36641438cbf0c6e369c6cb911121b20a243758fd92646442a6d3d08f1b2f0ddc6c187571afb1f8c6dc4cbf81be18ec31b863d0f161e1c9d79377061e0b84a4487b70b8232fc6be8d970ff2369c6ccc37d1b31369e5d88d9f017213d420e86a51fc2447c99190e69b2f365c3fc8da69b2f0df410990930d4a1fe471e4d7d9afa1fe468b4d7d9afa1fe46884d7d9afa0df43fc8cf09afb10748834cbf997e33b467f8cfd083a449c8838319212d32fe65f8d891bfa2f2c686c2130ecd32fe65f86a51b0e380410990830fc20bcc8d28e06997f448c20e8d870426427a06fc6370c7a19f43c39451197e37e465593af26ee0c3c17087b929122f1c6c28df119f637bc0b1821301721a9481080df1f9532fea2886370cfa1e1c6868cc10f6e17043fc8cbe9a1b1e1c3c5867d0c7a18dca288d7d06fa365c3fc908f0426373417087b70b8234326e6c7e31b9a1d5c71d4d978f0e1e2c33e863d0c6e51446be87f906fa365c17087b70b8234346ccc213211d365e6cb87e31c75365e71982fd06fa1cf43aa8e2d0e8257ba6bec7e30ff257ac3ab8d7d1b2e4ddcaf68cc09b2f36649688d96abdb0ddc3aa9377067638cc716908f2bda0634af7c1f918b157b682f91b1035642ec12c8f90abd738ec9bb8d9a9afb37349bb8d7ca8a318f433e878b0f0e51443f78d8519561cf43f687d51bea37ec3ab87551b7637cc1b982fd03f21d046225451867605643f795eb1b761fb43ea8df51bf61d546f995ed28a231141f6818d0bba54eaaf6c7ed03f237d2af5c7570faa37eaaf4c2ff29a1579ea1b8dc8ab17562c88855e3873a0e7c94a807706c5577e41c84069f2f14b40d990389f2b3e5436e8f96abaf426c89d90eb04ae1b7486392c12279573e0ac8548ab933dcc7d593c504ae1b747c08fad05ae1b62adbd563028256d427f84f51c95428684f86dd214156d684d8fa304c6442aac6d58d04ae5612ad1c59b0b1a150aa5fc5e126f14c262c985faa17f06cc2a4507fa97e4c227bbd07f1eee3e5412b8f84a0ff42fc131825d20fd42fe8498259217d145628a9256ab27562cac682632ab956363d690a2ab171eb488a55858f5a4342ab4d09f04c64442ab1c141026a1322aafd1270f5a448aaaecfab0f5a3eba911d2230bf9556646185f4a4af16fc92b85faaa930e841ce867d09a2136c26b829f05da1d7403b55478b7a45aa472d40b0d721ea4472553ba2ea49940f3553185fe0e1c9925519861e51843559518aa530ffc3e544e58da217b427244998d561262a91c6b10e561efaa88c3c903a548f691e84e8aa170e24ac654cf8bba54ea432c5b910c94f9e2e493e6a8ab0f0ca2a42e187b60b82a4dc3ed299d4af609892bc8c670a0ca4d4037806e18ca07fc0ff2b251b3e3679584aa1300b484d482987d620a29e9c07527a553ee7cd84691f5153ce89f912708d63ebaa76c3cd03a949a60d09268a8ab0f34a2a5235844648d2a25c38d2895539e00680092aad5396a388cf2a5db05b49764f899f12096485654dd8b2e139aa6ac6450879532e0769528a98b179c2b64e718b2639c2a5fc0130012035aa5ec66b0c450e461c881e6a47b4dec22c44c3898648f2864c26704b243228cad195086d4fb69f18f9b27da3ea2a54c60708b1528e1eb87bea5bb0fe496e527fa4fe13baa4ac01b001a036aa48c5cf0f7d51e62cb85a109c951561e88d0682e314840b8542b88da4472a10c5af11e1506e99882a10991503e1e181d4a7c74f8c8908461225d4fc69f18f9b27db117c7d053e388ce11b488d53d58b5616a46fe53c5a1b23e2c1319082a5db149497653bba37a10d48f4864506754ee67c4825d21594ea631d843aa74b16b42d48e0ea70f2f5470380b316594da682f9117069642ea8cac04f23293e661e694789ebb3d747d384ab1f314d5e1eb94030f7d3ba62c48ee8a69b420c85782591f154c6ea158202a61f1e0c42f530381662d8a97bc439001e188a180c29314690326064802482e30c040b852ed86024c3a969c0430871499e0379266a55b002c0048108a54f0f4ca624bf18b5a)) (q (ReplayFast.packedGroup 6 0x3a1c09c8c8d08b63ddc6cb8e870272279c3318ec71de904e69168f011e3646f477e813f0b42163c74481390995365e7ca8f011eee3c6c2cb84150412163c3d485a10772192490b8f531dce3b8422d9331237a20fc6cb8f0b1ea1365e186832d1b2d3c2e186859d0e024a4c1958d979b2e3c2a7cacf771e32279c33186e11e853dde7bb846908da116c743922d1e5a04fc77c4f779e763c06104863d1b713b9e3d487a7082a52f273bc0351ced3b1e3718f0083a321040e84e938dc23c0271ec055021a4c826e6c7e71bf136e63d487a7082a3b9a090c0470542048491b485f882a485a313c62710bd36a6014802b1d25218e3d487a50db20aec4314d998956108a6cbc77b011133e63d487a30546545266ec46d254532fe79d84671d0d32667438f2308c23c62646cf1908d23cb256ccf2308be3c624f3c7a90f4e082420986490c4523d6326864f1dad23a63c2870e90b33cfca088f2c90ab01a491448538c8a551a41cc6a50d462d02387c62908be493233cc64f0cf11aa63c3924483330f9c1df82fd080e066444a46258f4a279a06fc68701be180e32d86828bff0f5c2e093ac8bfb125c8df440587620eac1b1438590b2205210fc9b92a9a28f210dc9ad135e0dc44d5413985424d2a01dc2a1261900ce64e87e31951009e31b8033004e00ec37590f4807743d487584d90dba43da013c02f0276196c0178033256e1d74ac1867d252a04e406f863b0c6e18f43c587870eea0bdc17c92f91b9a009c01e84c9043600ec885421b8a0213d456c403ba13644fc833907d218d00ce01987870f1618f431b8139005e44c48849099226a1eb418c90e902760be417085fc8067196c3c3878b0c4a19f431e86370c7604e4017821b01be1dd422e8033109e214c42a88d911d223d410f8405007617fc888914f227604fc17b82bb070a08fc1a09583219917fe3ba87870f16189433e863d0c6e18ec06f8139005e086c22e8033109e236442988e910aa23d410f85ff22161b7409f911305ee4b0415d823f217517fe3ba87870f16189433e863d0c6e18ec06f8139005e086c22e8033109e236442988e910aa23d410f813b05ee17fc15d823f0dba434496091528bff18f431b8139005e037c32d87870f16189433e863b04361174019884f11b21dd442988e910aa23d410f8405063200ec17b82f905760b841c2823f0682560cac285fda1263262202d09b214204fc96082f720f60aec11f421fa1ea43e486c908308ba0c6487587ad0bfa1c3c20e86030d520a1c1448fd3026641fc9d793f3193100ce3c3878b0c4a18f431b863b027200bc10d8033210600ec86c932721f100ce01781390c6e18f410f813f0262426c89d80331fd1087e3c3878b0c4a18f431b863b027200bc10d82f9050e0b84763909f21461eb465b8add0ff2011485f9093036607f46698c99203e058c5c1421ba20e425c89191270dba1bac18c912521ca447426c813f22360bdc17c821f050e086a017c13901be18ec31b863d0c12183c306878b0f0e196c202802f2abe3e6c84b9123224e1b74375802d224a439488e932709b2213c88d88d9043e1b6417b82f3191a143c28accb70ff2337210fc2bb05ae08fc861402f8f1619f431b863b01be101409c863d0c4a1e1c3ba821f005e53cc3758fa3213654243d6831908c24c9c895884f10aa4a5446c88f520ce1c3c2ff8385263e0d048cc90c6843f427c7d5914f005a1184898929520da0e141a0834323324332017c78b0c6e18ec06f8405027218f431287870eea00bcaae8faf1ee60c6401d821f1f16214c42a88e911ea17f4387841d0c061aa4143828926463d7a017c78b0cfa18dc31d80df080a04e431e86250f0e1dd4230802f0a2a426489a8cf906324c9c874885310aa23a447a85fd0e1e107430186a9050e0a249918fe68a2b00bc3ba929509b2428436e906f22a60e141a083432332433a202d111220e3e4436e86eb08c2444c88584d9221104e631b863d0f161e1c09c84052b2655a4aae4405880a04e465f80df0c7618dc31e87870cb620e4ac187570a2933e689887ad226920e6ac6909f04ae433228ad55f0fde1f543f691f3286e381c20e90bf1c2110163c3878b0c6e562c09cccbf01be18ec31b863d0f1604e4202883919f214547e58f9500fe05045954cf99072101409c8cbf01be18dc31e878b0cb633e487386091c4a57243f0807f1c3a143c5954cf9907204e465f80df0c7618dc31e878b0a2b33e459595b509fe13d470e85151c0933e603f85011f4520e609c8cbf01be18ec31b863d107233e46cb92571c3a13fcaeb4d97880a04fc17b8cbf0272365c70e91a50fc238926cbd43719f332fc09c883901be18ec31e87871c0a42fc8498e0f1b22107484b8319224d20e631d878b0f0e20e485f8e0e9073441c7cb9114880b1e2c86c8139197e18dc31e867d0f161e1c84193c521ea43e412b86eb063242bc8758d9100d24dcca208d0705123f4a09cccbf0f16365c09c840521b20ddc67c87570fc6348a202c1390f16436431b81390f0e18f43c59373197e101209ccd97197e037c31d86370c7a1e2c6cc813910721fe46d48fcb2b6a140427a8db916b24c447254db9a4ae2d041778db923b63dda6dcc6eb2b6936a61be83771b52495c3f190210eae375c27a95b4907304ec41c4da99b6657a46f24839827232fc06f863b0c7a) (q (ReplayFast.packedGroup 6 0x4761c2868680cb1134245405d80ba04747808ef1023a0174780806509e223d43d485a10b2e1e942a58f270dbe1d1c794411d823a3cfc03284f111ea302208ecf3b0dd2019206fc1ad02ad0196032805d1e45019679680651e02037c08e86dd1e9d047626c8f2c81bf3cb4373806580ba01947938cf91de1019678080651e9a33e477e406589b229e4749405d80ba23d403280df0a963bd206fc05d00ca04747978f3101be1b6c79940df80ca017408e8f2f01be10fc2d0859706563b64130825f1d0606e4781411d80ba10fca3c806500ba10fc3d486590b42165c3d286d909ce0b6c77a406580ba23d421f87a90b42165c3d2873f00ca18f432c813f0db2139c16d86eb1dfd019639f812d00ba23d40328efd18123d34316813115b23b843878121088a3a9a032c73f00ca2b6402e88f51812037c21f85a10b2e1ba477182611d1a0494273406580ba23d4604873f025a10fc09886c122ba0194902889f114a48943748ee280cb457474c8ed1008e037c02e843f04c239fc032811d289111164508444825b017447a87a90f461a7478d863d025a1a7478d805d1e2210fc3d485a10b2e1e9436f8f1f1dde1d1e32c86d905b6139a39fc43f00ba51e2387c43f0d831684a6e469d80ba3c4447a8eef0a961ba478e454b8f521e8c32182a30d8104960208065024a5122096c6b91e39037e02e80df11ea1ea43d1812d2bba3c72096c05d01be3c4409686e91e350cae8ae84e6825b017406f8f1102621b7c78f8eef0cb22b644318ed481bf017447a840d02621ea43d387a30f4a082406f8039025a18b4195863d1916129465d8ccb136a26c466684230c46227c325867b0cb2196c66486df0d3a3d5c39f87fc865704b406f815900ba23d42c787a30b3a0cac323854b0e1e1ba479a852d11bd1c3e7978f51094a14b4662432b825a18b406f803900ba23d420681310f521e9c3d187a504120cac79784a5199626d44d88ccd08461a74311889f0dbe192c46c8f4f0ffa487c3308ee11ea61d1c40a432b825a1ba4326812d0c5a017447a840d02621ea43d387a30f4a082419592fd1d3e1b6c25584451e66332c4da89b1199a227c8cd869d0c4623843fe86610e1e1cfc79b432b80ba3bd2096c05d11ea1ea43d1812d2bba3cc2096c05d11ea04b432387a90f461ae479f412d81be0564a19805d087e04c4096866d090a32f42968f46825b037c0ac943300ba23d421f81310fa604b42968cbd090a0cac604c7a90f4657723e9c159074a163c05484a703c233145bf852d02c63d546048f51192a50943e940df8b1e167475b83330a86037a096cf55025a3aaa06fc0df1917017479648df99a61a846624445806a366206fceb700ba23d43d487a3088a129425380df0c7a1ae4195c63d1d524bf477f40df894e1294199813101be0cac65e841f084206cc6458e9b1d563a9c73a878300ae237c3874c8b866604b47868f4d1eaa4c3c746432b80ba10fc24240df8666017421f81310f4604e4195864301be3d52604c43f28f11f4e78789b50f521e9c1d683b3041218f4311865f0cb60d947728f59068a327a222c05d11ea1e8c66587a5199a26d40988cbb087e1ea43d38209090a18f4311867b0fa6332206fc48501bd04ce8cb85f481bf330465e870d1925017606f8f3b02663d0c26e805d114e466c22286e714f23bfa222c1310f521e8c096864319f21ae42508e991cee3bba02ec131088a01747584ad98f521e9416b94b4824f049c83a4a7999f23cfa09cc04b265504ce06f8f3b0db63cfc67c8ef881bf3be467c80df1e7e18f490a86dd1e85037e09c8cf901be18f43d487a7041219ec31181330f461e9453c8aad0d423cfa099c7a30a161f543f08a9a81bf04cc0988ad9181233e406f87a50f46322c71d87ef1bf5322e36e87c322a1302631e88cb02620edc1d687a30f4a1a1c8f082e51916302403d87a50d9256b4768838b2861322e66186c919152b6631e88cb1e8504ce099813d0266120c83a8ad8826704cc67c8e7e9813356c3ea8d5882673a1c31e843f0b42165c2419359119604cc83a84ee95b3165c21f863d119656c2099c3b7074a04ca09fc7a90f461ae209cc5a10b1e33e401d84cc826304e4098845b027e4cc464c48f58b42163c263812d098904fe47a813f009605f484a48f5827e116c343813902620e1441f8c98870b163c2ce946c827f04fc09c8131197e3c9209fc13902623a1c2338f22827304c40208139212a20fc1c28ad91e4904ce099813f05690e160988139107e010484a838508be3cea1c2cad91e3504e609c80650b2e006409887a90b421e9c104838511ea3c9431e8c8d0c4523d609c806702623ae40348ed700ca3ab4045830d0b2e0eb41d988f51d8e07c41b7825f06860d8c56a8c0901da19cc443438582720c341d6806700d21e8c3d283b31b2e3b1c1b783631dba3af41a1825f070a329c3e98ca89d8f04c422d858f0b3a2b64783933123d650ea6cbcf3b02720194098845b0b42165c31e944e991b196427741398082116c04a813d027121661038ff88273116c0208095026216842c7859d02724d2c41f91bd266203349c784cb0d0e1a6c7918f3b08c6216209ccf191e461174796413188b616842c78f771b2e3a1c91681391d8e511c09f8131099646f46464ec788b63ddc6cb8e87245a3b1c28491bd1ddd3b1e22d8f771b2e) (ReplayFast.packedGroup 6 0x26ee008926e936b0044a0b49b1802252124cfc01128fd264e00891a8931f0044a01497780224e724b6c011270525ae008922a896700442594945802247b2311c0110c4500960088024926b17a43aa87c89263010c21b491785de025247ac05704c2099c76048e18b1e167495f48df826e0372452c7971949226e77b8892851f0ebc1d08334805f1a1c32d802f0d050326109828e817f004405f80c88ec300443219416895700443b081ea8953226c2548fe9094a3f7a254c4a90956447244dd13b1fde129c89145978a1a12320aec38726310046008815d0b2d105e13d82ef05d105760ae841690cf17943e447fda2f61ff412b9480803f3e2484d4011803e00423fed0a904b6436a2d0c2131f911116aac81d487df0f341f74427a30a07a220bc7f90fe6291a1c2d5591dd9057621385a102ba1fe4519415d870a219c21384170ff225ac222815d1eca263c4f88c0f14121ff48c44427884e1fe452644178ff2105a433c7f91471210e2fa881591622352338c3db233905760e3815c8c2b10041754419a2ce0a4a20ac8430be9104e1f886708643459ca6542dd80ae4c120aec7a526fd02962da870922fd008e7768019a6fa14ca008c01112ee01140fd8944802329043f78a9b039a1fd454a801906420e34008401994821fd454a87e315461fbc54d81cd0032004439183d7014a50a450c401180460044209841903021c8416e40a594821fbc54d94e907c61fd454a83c302ba3d942d3929f03a500660e680a5128a29043fa8a950fc62a8c3f78a9b003253ac52087e315461fd49478a94803329040ae8415206a07dc4cf83e7003228643ab857b249e462481d950715163d942e98a7f0aaa27fc306c1e70a9749947764019933e057401180190682152c80c8385034d152e20a8183031a2a2c3aa85708643183430a8415082620541908683008a251409d8141090d0c8620a84130a960c8452b481582ba40aa30fc5cd01960782204c5cf026e0e961ee81e0865b172c7b2426d87ae0ce20b2c2fd06ea1d0c3a0415d948222944cf83e70a96295c20c8413074a4f9c53f8159122e105420487ef1536173c1ee881503c207ec2e980a9128a0cb41df815d02ca187c4dd837d080e225444d9167121a208c43381e903ce038c07480e501da060c40285ed0bce21845518a8b031a28641c581bb00f6046c278848509d219b4362826d0f8a1954121461f80fa183430f88a18e6e4b221d2c8df12ee05644508a7f02c60e92452c8a5152a237c2d08a7f03e625dc0b181f70659237e2138a9a914b07cc4bb81590eea183430f841303ee2514196807d02c629fc2a488a10e650e962a58a57082a104c19680930749228620984190b8e151240ac7a3038a173c8c047fd803e1ff45204417803e29042138a4d082e071420c84450f4616943fec5ed0b2d109e00f87ef084d186e394948a8ab70feca8544458b4e162400f8a410c3629342e585c70b9e28b4519896b09f2165c3f98a47088a46242ea851b141217d446888d522ce22fc4118293131e518439e855b030612e40fb80e3126202cc08b461b803e109e3f68a4086571704945401f884e178c20a8019082e007c195850b09ce186c8d281f90211186e195850b0bc617ec2e0861b0faa1fbc529461b8ffa2ab2213c5e30a96186c30a8415082e104c28784e7084e03e436c88630246121c40a48638b824ac240aca5b0fde289a3fec7d50fc629323ebc50b09090cae2a58a270a961ff42fc88150656071c1d98993126a03b44ee91a50fad20562a587fd102a071440a83b310c624d21d9c1411ded0cae1d9832b0f46297c3ec8a5a90c725b41e184f10a0e2954aad9414902b0ecc3d187ef14b51ff620a84170bc6139c213854b0032007c10081f902121b5c3ebc7e314bd04e609c90e88fa717842b647478bc217ea39fc1ad20d51cbe36e91448e1f15547e346c1835a41922a5c45b0c1a185420a86c10a961a0c897454b882a1b04209911b002200642a5845b012a11a409e912a8d83116c30a860d0d06004400c854b08b60254209813d0d82447422f91388d83118c22e91208a97116c30a860d082a104c2a5868327c5165e3fc85968d3b17a42d245a18e4216822a5c45b0c2a183420a84130a95189e0c095568b43104c20c82dc8b2f1f84529454ba7e21a0c7d4444594721f8452983858bda0e121d9c41708320eca213c5e3284d0ece2fc85f70b490e962868486870b105420c942e86c302cc9b2432d928a01f44ff432b8f4a17948c042698a5a109a12ac03d29ad04fe379825506c246943b94139a1f6155482a413189061a1a096c6070c221af2040c10d010104963979530824315149c48546823b013c02b93f52685015e02b81211e5901763ac856a80af017441f8125066604b409880570a2212ec79f811d0dce3cea098c12500ba20fc0968729065a3c1c4f381310272015e09283331d6e017441f832d1e0e279c3258131237a11fc23e84711d0e3cec791802b04d2015c90c41398f461e9421481390ef61e147a5865b1e7504e67188e390fae38da096c05d107e04941968f0706661e9c1d287a307664cc499e8ccf08fe11f423884bd09761dd47438f3b1e463cfc6d482690c4d049602e81250c9204e42c7859d0a8e013c8e1412580ba049402786492385049602e883f074a0ecc992412180ba1bac79f8e891df1)))) (q (q (ReplayFast.packedGroup 6 0x183c310943719ba26544c88a5f0166248c7eb841d13310c4610085c103f20c044af861d0c2e183c00780210c4212dc1888919286e337449b8a5f1266248c0c0893b02c6107481948e7801e007406b957f11cd0c464af85c103f20c0425b831107ce0efc100943719ba245c49190e1077e577c53049238c3a183c685830f07b61af248bc6170c1e003c00b80950d063b4225bc31107ce08042e086170c1e003c00e838b286e337406c8683122e248c4ab84b705ee46944c049238c2e183c341838b0372248c4d68a0b141a01fc33b80b31ec1248e10085c1041a0824491939307b60abc38087210f120bdc7589277130d248e30e860f0d7a0be418787b7096e1c0475889b6922f24644958937122e3e649c98922922f1c043908eb11275153634184b78416082444143118402170418881b906c726bc49689670c2e183c007801d286e337406c8a29144602cc03f86830cee3d82188c92d12ce003c00e943701b228a40598fd88603257c180898b06fa2612180c95f0602020448b821a86030dbc180820112be17043d1800f0042082400e84b706224e4cabf83db0e4203648ce918d03021a6c04189af06e227cc2a68363016626021b1c20b041e283453a8363030654b22a6ce91062e3a52188c4b7041608342a6894f0bbe0fd44e18967138a28141e480b112c620dc8b3890d2a5a50e4188834701c654144ec49c386e2270a4b1c36f001e258c0e781591d69253e5278371143d245e1b9837d1409153600784b706de082c1078363035206b475a800f003a035c1b7820b04120be42a68ed11f263ae44db81631f7915362e086170c1e337434144b786de082c007820f125a253c1b883e70bbe24ac1b181830352079c75a89f28603257c010800f073a342c0c085c1251608041ce8d0b0c4200842a685290b82467434d83ab06de1e8c30e860f001e083400b8209003a13c42fb85a5091e12dc06c850b0d7a0abc4f989e1107a22c44f681a70376245c1808371142624aca8f89d686030c0450249ed81020fdc4f68a35125a547c4ec49ed9302261c2da87e3129e29d405984b093c327b44b1808107ee26047768a8312760c444f049f3908a20944f689630102261c7768980930f1f8c541454d8b820e748ce8d0b06de082c2f085fb0a9a258c41b9167130d258e4f6837112c63bb450849ed92ce3bb4517498784160dbc2a683e10c1e003c4c389c306e2259c5278a2f0bbe058c0f38343286e142c8e190251452107451149c3940a1f8c50f454d834215324c3c36f0eaa33e43cb850b1d7d257e2e089c313ee261c2f085fb09e207f44af81f9040227bc4948ed7107a208ca1b89f301661f8c08b8a0327d627524c3c9f903f207f476a836f130e3b9441b9167052627b40408a0307ea50e476f83f713aa3b8a772c95f138627dc4f78ed7840224a4a3995651dad3b8e10089289dbf1774105820f0526079caa989ec93873b541b7820b001e083c68593f91d6a0e741de83db12be05644e181f9040206a44c3892919a60d8c05889f913da22640e74ed98e4245aa76aced503f2261a76ac1fd040227bc4af892907ce0f0c76a89c32afe43844f94ed7938655fc4f94eb58b820c3c39085490f32151c75a93089dab07e44c383e71f3250dc4f94ed1841608247b589569d8f17a4aea4ec1838a1e8c1ee918c93ab261c07689d493031f8c4c04eb9934e02c44ab4eb78eca33e2758c3712bc93ab61df837d080d2b9605a80b3173120e641c8ae50d422bb24dac2e9136a0b8a755c07d16ad3aa63fe89a69d4f004c00480d89d3f179c2258ede9d37186c8de944a9d3316f421491a10b361512749c17d2a8d3a2617f838706713a0e3cd85b31119126614184989cff1424954416b8b9e05ac0f04e778ea61b4ca944e758306079243fc63910fd38de3b2875f0c4536a62f185710ade13642c585fa9b331764a654d97816256e49ff4d5b889653123b0c7550e2a32f467c441784f6105c17782e323161d841574cf98bd21f22193c5cf275e4b24556832699c7170466ec50b2515334e2e085e10bf60c3c390954726e24de402685a2999300640e94cc58a16218a660c3d70f7532fe2f285c10f9a25148db40238b6a058c0114cbd8da21b2c3114241805a096402a944304810a7614e82ab077532de65e87d50fc632da65ecce30fde32e265dc347068642e2654d05d068a413a653c0451281322e3d1858f19153266048808d0049324e3dd85890b221f348c689ba991b0a9c17c4c8b8d721aec15492c2981322b492846798c5201541308cdd102619e256cd43f0ff21fb465b4aad87b64b34170919d0d5a188a4a2c661233a1a444a240818eae4ce2029c6910cc6188a014c05300520202551c42d01a2131a54dc51b0baa156254ac5e1255d2a2e0c9819d017d29fe2ec90910be929e62f6849d0d9613aa261c049098610f432287be80230044a8c4a5f80224bda52dc011254d295e008935694ab0044aa740fd802203f2529c011230529360088fa4857b004415e44e180221382405c01110152206008888088af004422b41978022065a523c011248d290600892f494730044a434a33802251920f5c01103d528b60088f82944f00448bb4a198022566a504c01122dd27fe008946a820b004408240fb802203ea312c0110c4927c600892e8876b00441da49e78022518a4eec0112955) (ReplayFast.packedGroup 6 0xe244f34079871a01e2494c38b2a7d24761ed8eae876f0fec4ff43b5876e0ed248cc50922c64b8c0e581c908aa02fc0128431242523e62f491e5093238da473c4970a124dea450c5e91c6e1f3230dc3070dfd12fe28e8d5a87f31c841ee817723fa52c42a488d712950d8ea25934b0c35086e18281932481083e3d194c283df24641b141ed87ce572c14941db841a08244e141d987b60ada0c0ca1505262a1a083c3711f31007e05989a2803b0fe400e83db11ce042c4ac810707fe329c281818101521fe400f4181803a0f6c085810707fe083410482f7055d041e00e83db12b2239c0858ec10405035e2cd84df0ad5007e4ec89a313150076083801f11ce0114085800f003a228406b401f8216003c00e810701ae3b0400f83ff07f1007e085800f003a041c06b8ec101b60764473861d0c2e183c1058209030257640f685ed0db2100c0ed88830d021a0c1c58505041e13a497c801f1e8a2754281893b13c61b2454f41db83b626e20f6c10b001e007406b92c902165764007801d01b6125c06b88e70c2e183c1058209275e011425f84e703b6220c97c86810f1a24a20edc7f9135d0606085800f003a041c06d849701ae3b040e281dd03b61e8c30e861712b207bc0f686d90b4a4b9c25f87bc820f041c4738952820f060448e810b11ce086c47c8a3d138a259c9ff883d104625f42a6811b020e01ec17a892b135d24764738503147923e64738a3d043602742a6421b91ce042c101894b02ea05dc0d481b503660f7476081810b96183c31087bb0e6e011448e821b0ff228141fd854c8437042c1058209068224fc3c3854d02fe0ffc3e3821b2bb223e44d4491d8216239c02288a19d820bd43dac3ff0a990fe61fc854d8ff21f8452741818302042c17c43f991ce042c65343a58bb24802144c3c9282906060c081b30372083c14483a5129615321d2c20b04123f247e682571f9d0a2610489a7136626ac05a8fc91f7a0c5c7e7420f841e0824943418191ce042c007802104120e942e785c70a9a080c49589a7136e22841eb87b50302247414443a591ce042c105820d04120fe41d2854d04063ef47e4892b137226bc4d389b312ae13eca1080e311420e741eb82e3135626a418b896e9143256449943f987f22282499c9b9135e1f944e048a1841606d40d48929135a269c4d980b51f850fe6473810b0416083c1fc8203036a517a1fcc8e70216082c76083f707f2576408a8175036a05dc0d484f106d222844998787259124ce105820902fe24cc4dc8985135226cc05a89a29143183c31088a092f3112c60448f9a94a3ffa473c1fd12f2259c4be810b11ce23e47e9497d816202cc4e2957f145123e64bc89d11486042c47385c10f461874106820f04120bdc4d782f907b655fc15b87bb0d36020c47c87db07fe293a2a6c97d0a9925e64e889c9234a07e408589d10c2e183c105820912f255fc17a868111061fd44de497993a225e43fa89e9134229b44f6c0ed13c313f44ebd55b2ac925e63fa89789107220c3fe49d18bfe03624e4c7e30fea2a9a4e1c6b7056d268e6cc899981da461244ec38b113926561e185b903a5261e9ec85fa8ab7258c2ad80d912320e342f0820f04121d5417587c9073a52e46d4497d816202cc4e4455b8fde156a4afc51b0045156e2ad80d912bd156e546891912fa082c4ca83d312b2268c1f385dd286e266441b91670526079c50d81830ab6261a4ccca710b720f0c30e860f041a08240ea80a90d720ada4cac91913a22a344be89630102286ca1b8a7128e220dc8b3829303f2268a4c8c3d3056d262612d8e7c92fb1fbc4be49878416083c10483871d9a0e7419a817d1d8525660e38958930306349b3496f87ca3e624b1c7ef12bf1fd455249598f4a10048c649538ff20112144d01d1f7a0a24817494b8b9e0e9249fc93f129632a4829494b869632ec854493fa1c632ec82e493ba11240c418b90de9267082c1048ea89257082c1048fcd1eb609647e4492984124f1248ec9ab02c6255a48cc7ef12a50d8e52487d5149d0c062b1927e81b30c0410080d906de0d8c494894b123a07f40d7838b036a2464496892b05fa464c49d8933112a459c149893f126f178449b493387ce3ab4490436386c61fbc49949378b7a14748b587890add24ce1b180d906de0c0450081fd03f20efc4be89a307ce24cc20343638602292406c836f040227bc0fe81b90716259c50282fd232628bc2de836281b3080418080d912961fbc49640d98042003c06c81fd030216f40fc8159126e0c044af8959060203640ac81fd03f2008400781810b7a1fbc4afca4912ce262c8ba883d1046178ca1b85fb145213c405981170faa03b452791a513b1036649b820106020364524894b03fa07e44acc97d13460f9c49983bf080e0dc450d808112a71f8c5544933912e2094ab2943714e124760fc891c81b324dc10083010fde24b40fe896712661874307800f003a128435080b301b21ae47ed8fc106360cc24a7c74b0e8124de1808a010fde27ba499d4371451245e26c8570860307f4180454d92b202d44b744b78a2217ea188c30f0e4212ec2a4430192be185c30781f906020804473831112a6262c48e83c9096e0e2c0da898513120f8c2038897104a3bb4ab28999132a342c1878e99191a153225bc1f90622254c100891d11ce0c042e0861d0c2e)) (q (ReplayFast.packedGroup 6 0x224644884ac93d7177c3e249df8e621bd49284587a86e46944ef432986521fbc2c349e38eaa49422c3c5870b661e6c0df8411081e08040fe89cb125e278c52885e513d6223c41b826b145612de2df84b693d724bc0f1840d0bba28dc285844b19ba50dc8d288fb14563db405984fd1fc9278e2d9879b037e104420785df111e20dc13594371455161e4db8a30865308040fe894d12fe292c1e183e70b0e2aac2f18cdd286e46942c58a7313d65054076883722ce547c0f28a8f03060ca22c3c1bf0822103c3ce85df13c6161c4209565286e29ca4ffc7690ae127ee04981ba93c7169c66e49dd882210340c68559118a213414949d98e860fb40c691fa939707f44b449c587f624ea2f5c5eb26f126fe1eb8723285109061a5824083e303ec0f849bb8fd63aaa4dcc07d164d0a6e14d80da935f01f45ac499981662664a65426d85fe09b2416c5071059241e2e287212b46150c483851f0d56076a4cfc0711205266e3f38bd2932717043df499197a61f545ea498f8b8226144c5940d0869262e2e08985233a1edc1ce83d70c8a43c49a94985897649824bbc281014d25ce4b98f9104b2423a4b9c25704ba3dca176c27b05d925be2f185072549027e348809e8263196c97f80270261091631f869303b5003e00782449143003c45048f9801e23e248cc00f123125b60078c9892cf003c5454053801e014a4b1c00f197925660078e36928b003c4a24947801e2ab2193c00f064d1d8600787609277003c65f40bf801e02fa255c00f0955004600780109257003c6dc4923801e295a43dc00f10f503f600780fc9243003c52942bd801e0af2270c00f09c1202e007880a9103003c440485f801e217a22bc00f08ad065e00781969193003c49d4851801e29023dac00f12dd1aee0078a3283d7003c0f54627801e28b2311c00f144d18860078a188c3b003c50443b7801e0eda082c00f020903ee00780fa8c2f003c495460f801e27722adc00f1315153600789ba8967003c4c242a7801e267a10fc00f165d083600789928417003c4c74209801e25da0ffc00f12d907be00788c883db003c25941db801e188a012c00f004900760279332801f0074007820b0412420c857825904ae3e2c0dc90d883b3214401b401d935e076400e892104021fe44dc41d9928e26ba09dd3ef0276435412c8fb28277099c12d8f84826b0f5c39b40d982520bb2010c2712761005e1df81ec801f18743078135001e1ae4a1b8a10801f1ed400782010a9a0a9c51e400f81b204d40ed84c10f6a04a409d87a30c1e003c00b80210c4217b40f7843b1d3e14a4a1b81df038e0eac0e283a30f9a1eec0ec928f1eca1e2431341ef8bda1ed4094814103b61cd43d180d90c2e005c21484590e8e458c1d582eb03b1076e06c860f001e10e421e8923136e07660f78a3d0fe6290a09ac1db0f6a04d40ec8e7f0b9628420ecc1db03b228420edc0d90f6a183c007850f246604d49548a0b087106061be8f9881b306043da80d92ac607663da813503b205040ed81fe83b3083410481d883ff4ebc0ff8a29138a2804501958e83ff087c0ff91a50a9a0a9e3f18a9e843f1fe453341ff8c3a185c30786210ff2278c4b983ef139507be3fc87f51521076e10087b481b306043da820d041204d4ab181ef13fe258c50891a503fe156c06c899b1322259a0c0c7b502821ed410087b50d76183c30e82a903b6322c15382ef0d36082c0c089af13b228f4501854d010626fc5028235218d06063fc860f0c3a1ae43da81290d3626e44f1808307ca1f8c3fa918d153e2a441fd89591246087c50a8a7b03021eec7b2870113f63ac40fd897283030fec2f6858b0b9e1ec495589730f8e0f0c3c98407035e22542b791670301076e8da81db142327fc51e87ef152d1aee3da81350c3a183c35d86bc941b02e4a8e94708d77187430792c30b961aea505c9b70879266e514855b14cd259e5058966830306044cd4a0b938a0fbc4ec4a03947a13e45144a01938a259c05c8a288f6b1ed48d282f693ff1fb43fc8a488f6b1ed40f749bf8f4a0fec8c6496392c629243f38a42928f26fc3f88947137127463f68044928f07f42ad492d8a1613aa3dac7b513a224b23dac9470f4650d43da82f707fa46324a3c3db05f124b600e89470fea24b24a0c3fd041d1ed600e894104063b043da82f693f314742f389f788a601724f9c5c904050b769c293e10f9101a603480410c8e0b724f7c14700b21fea4f4c30527b9279e3a8830706cd275628f85fc939f009c34c49c987ba524240dc6390c6e1eda20bc2c31c7a206c11f42e3856620fc264424587ee09ec17182450f460f6c20b89770392437220bc3db0f460fdc13d8ef723a6105a4e1c75d023127061fb83af060e26d24bec3bf12f925be1c4896e81af165406b429d80ae0a724dec5cd154526061f68980814b058c0524269807209a209fc669027d076e1ed81da8e8f16f43a349b78b7a33724d9c5c71db126c62de9370824b0f5c09249ad8b96548a4d5c6351b4d1aa631c86a8876b0ea41da49a980ae4c1a166c63d0599269e35794a69343015c73c46f780ae3b2a22bc60708ad0fce1f986f68473081c11c434987d60d224c5c7a3292526161fb89b086af07241ab497d87c6273a4b7c3f71471255e930919492a70a8ca0d4103877e040a49dc3fb148d24ce1e88fd09257) (q (ReplayFast.packedGroup 6 0x17a428e85c70f461edc8ce872b073a0e8c4508695236d10461ed957f081710d493086450f7104ce3228434802304cc2c3801082ef171c0f687b6826704cc20580110fc22942099c40b002205dc3f6813305d624d43aa8a4b074e0ffc4ed945309c228ac1f789c705c2251c206c761192e258a099c0110fda102c09985ad146e26344ee928f140d04ce2d694610e7a28dc5258133002213e42708a2a826705dc00885af082210340998ca28b5b00442ea85d9146e18544c6440f860e508a205c7f9002110263ac879286531d643a781da829f142493e4011865228fc00887e3154100461948a3f02ee0ca40088a7d0b6a103c54485ad1532102c20883c3108626741f3814f1526260450b83fb081227f41eb82ff070e224441b88b703a614bc0ac87011d1122462ee8411081a459c45f81e726be155a204c177082228120a7c3290812053c19485ad1532103c5448843133a004453e8177181e27f427bc72309ed053e194840f1512210c4ce85dd0822103439e8757029e285a421c32910862a4c19485ad153251843a6840102ee138431091a514d20b844f283ef1399210e194801114fa05dc20881f7128601f450289fc80230ca42d68a9910862a4c51f85c71eca27f42078a890022267400b840880230ca42d68a9910862a4c51f8d0b07b627342e38f6513fa05dc008956d14d2285c1f18106911f125ca4e484386521fd451f4827842225f23f2c52329e9103e3f285e906521f3467c83a7073a0ffc51f89e5081e0ca42d68a990f76162c2e586ff14d21ee40bb83290b5a2a6434d8a0d139a1acc4b1440f8652103c53e81770fca28fc2bd8a1719f216b454c87011d62188c4fe440f86521f942f487cd147e0e742d68a991a16103a3fbc693233908a617e837504511fc61ed876512b2082c359822529051f961948a3f0eaa103a2cbc6b30f7d15ce24e86ad11b915662e289488987173426144f7871a1e4a261c513038a125c2f38e9f137a169407980f50a4a0092204d28f142d053e0c68293025f47e42af40c3833e030c068c1a91295030e06180d10049036e22a94c4803717b42e787a3038a138496493af28a6251c26187150e3e09144b187610b4a1f2429487870036003400a814f1296036c204811f025e165c91e43618852144cad184c682ef05dc3f0817706521f8c51f417782ee0d841948a3f081f1fd454943618b0e05de1b081770652103c27b8a4b0fda28fa27bc3290fde1fe454c440f881e294419487f91541103e19484f7081e1fe4544440fa592103c9d744f7a5924ebc31f8761146d103e31f876086c30d844b443f98802480a0bbc17712d205dc1b0c3290ff225d20bbc32903f60d841fc85d502ee07cc4cb89dd1456283c3f287f714ee4a3c537417787f207ec2b985d50ab213ec2d584f702ee130c2058411081e17d478b8f1325e113de2d5840b081e13da2b9c5d50ab2102c20789390b5613e42b984f789ee252a2b9c5ab081610440ac817724be24f22acc559104e22442ea85730f361fc451584fb0822103c0f985f5131a23440df888e904f15642d6c3290fde28fa2acc329081610444a68a73153213ec2ea85ab0ab205640bb925f150115661948a990b56175427d840b0822103420785ad0bea234446988bf115e328c2ac84ad0e7a02d44e983d903c217240f98a81134a209c0c68a1c8b5b0ca454c85ab0baa13ec205840f09ed15ce19485ad0b6e29a21fcc1fb07f215cc3f6884291231fc449748438ae61fe45254827837e209c3ce933b1555209e2d485d50822103c44688d3104d15ce194836086470d1c19143f986520d849648701081610442ea858707f215cc2d4852f1172234c3fc892f104f140c2fa45878ff21fcc52245738ff228c2261c3dd0b9e130c4a5804d244e10f432089c8871301aca54857284db0e2413644f78152210c2564361808a250a194c36113960d845008361040224bc27b8a370bba22445288411081a0ca42ab85590e7a063499c8a0686530d841948a251122294427b8501146e230446288af109a209ca8f8586904f102c20780b30b7212b227bc20106c250dc51584f711222944205840f125e272c0fc85b90166263425688b5104e46944ed80ed28b513de1b085e109e213dc96b8a2a89ef0d841948a2509ee0804497489186c250dc515879d06c20ca451289cb040207e4497898d09ee177c2dc840b0822103c0de80b31121252624b930b0a3a072c0e4891b033e11549bc491b841a0094218854486c307e40fe943712360d844cb4927886e10d400494a8924b10d4930891f8c8a1eda48dc1fd123612841b0491b83f2246c0fe8954923707e45048201123d0d863f787e30fea0d84539897114ee29bc2e085ff010227d4507837105fa005c53282eb073a342c3dd827514c50d863f183291236260c52e84f506c208044a8491b8fea0ca448d892514b213d41b08201129924963fa85c110c6284c1b0850f12924694a298927128e0fbc492491b87ce25fc4bd85c110c617fc040896112ca0efc1b8850f12364694a29840712ba251c44b895b10d602d435293b2942713c49454a1187560e8c49d4a0387fe24ea194ca030652338c0fc89a4941717042fd4a0989fa0d82502c7090045280e3f78a028de30bfc1c386f094070ca4500c1f913190d86205840f2aca16e41b0400f85de003a194cce30651) (ReplayFast.packedGroup 6 0x28b2361c7e10fda3892193c4110ff24f5428191a528a624d436583270a2f1fb46a7841518a110463fc8503082228bc07083f909c6066c28b87372989145e07083f909ba1b0c383913e88231fe428187e10c2a1fb47128e110336276c4a3858b1ab6104428b4a2f8fc21fcc71149c993924b249d78eb70d5a082a4fbcf65144a162c4fb440d85c210344504a2d81824aea515c1e1035215c2514c0e128c21d7c4b14a279b7e36f420e8dba944b26349bb4a23804e1e624abc4350c8a255a50fc44b29b528764ac8cf8943714742b580752411248e2e589228fef07ac47c455b8fee156a2d4c5af0b522f2a50cce111b263bb45ea4a179be22f1c7768d848e6f0f6c2c585230f761cdc8ce494184f62502171ce0301662f42069c0d305c5285602191b294270f141e18abe934f27c406984db09c613244d3843303b5283e0e493d08b2f0f6c38f859692cb49cc0dd40c592ca03140124a09a18e0d0c8854a078916121c31d843c9087112cad495811086122a068c1af0f2d03060cf8195018203424e4c5cf07b2188c36889c9131a25143f247078e0e363c710870d1c191c1e3838d910e0a3622500c5cf0eb2251a4fec58b262d27d617f836c93e31ad435781da92cb259401244cb898e507426549e58cf619f40ed49dd928e276e22987590ae107c61fe81f092ff148c2b749758e9e26324b2c96b249124b673894c482bb06840ae45179c0e17cc28b8dfa819f067c49640c18182033a39bc6b30e6d256e22592688a2f145c740492d832a00920a6c5cf029913ae18795070d560a9a185c2a70f25041e0839437061508661ed8d0a820f13ac08391a504320c2c275810703fa1f8c18884fd12e246942e08cdd17f202ccab2883d104625fc08d43498d4a12ba083c4eb020e256c27581070432041c4b8830b062213ac6ae892d03f2317c2ff8d9d17c60f0c2e080811142374417a80dd12ea343c74b8348925b041c2758971125a256e3fa8e42925b006c10cc7e31c8d041e275892d020e1f8c18884eb04321fd45fa8d6b13da31c210cc4eb12e20c2c2e087f517ea39a46b583ef123a346a083c4eb0fc60c44275892d13ba041c5fc8d6f13da31d2083c4eb12ca25c418585ff062224b42e0808111420bd406e89751d2e256c10c8ba11a5633a40838d3a8433086407689e1175e2e441a48bbe92b7256c5b7492d83fa0c2a00dc3dd1a16006a275c9e513e237fc1888971061627944ee8c4b125a340405a84fd0bfe46946c58e191292038c2758bcd0ece084c65844eb8bc617043d181c525924fe49d7871f0e2a04b435e82450d76027c2d284eb0a52142c00a8458925b0f6c5018e191bfe13f44ed83db140638642f185c10bfe251c685919d1b161b54704869b0b6207f45e680b30512252441e80e3116212bc258841d091e24b46f949f1a34a27be4ed8e1893cb0c446ff84fd12e20c2c2e08d4913ba312c0fe8bcd0b720fbc4b08d010d3619c24eec1f90615276e3ed8e1493a70b842a648158b5610742fa8815095d271e2a6952886170c44185804492f721ac1df83e504e24e2c9aa40cf819e0092185c30b127908661e183bf175d085e10b82190c090c2e4b88311061646943fc8bcd1a921fcc70a897b1a020fbc4e3497b91ba25ea4e6c4010c41272e0a3800691bb10042f888dc86171fe44e5414d93a60ffc1ee81c50f4645cc4e692c9275e1c5438f812d03d627c48ee814d061652544a549cd87ba4b24a4488510e2a27324e9c2e1128e4b344e6c1eb0ea654a24e5c97103e6173c1888c4b0fe638544508d01137a0e944e3c4e11bfd26f68d28d48800f063c19f8006934b1d340f5499d8fe638524c6c6b30d5a076a49ec7f9127925ee6a48bcd1896007cabf8dfe92e325ec70b898d234a25c24c6c97b1ada0c444c68e1703f231cc07681fd17ee2784a1b8e44932f0f240ea401f89f6007a20ac5d9082a36624c6c97b130739943fc8e1692fb1e4c3cc8131005d25ee4bd91a50fde25f24bfce2f00fe33624bec7d51c31095612a923092f71fbc4be8bcd1a9225ec188897f0b761a8427e896103f2312a4bfd4371bfd25f60fe897a869309c407683e506e20d249a34605900a18124bdc9d1062125d64ba80b501662e424bacd0f01622f8a4b8c7e31cd525a60ab8024917322e421d4011802227ba400c011100108e60088238800f004400347fb80221fea302c0110c09236e00888da900b004440247ff80221ffa4b2c3e707ca309a4b0c0b3103925769c693952369256e61383ef183925562d9870d10f125462df8511256125368b0945c92934614a1c4943a276498488e481d81da045c40e881f22ce22bc9b794ca927b1f8470c431186222d443fa8b24862324f4188492f87b624ea188cb25125e250c18887ef16a61704450431195ce2ae4497894301022c5459283e30bca2524581837106222bcc3f783ff27ca1b345a987cd0a9a52247cc8b3a86232c94497894301022c541b882fd078606f41f182711f32101c59d8895112e222c412879b0afa3bb4a888b53168a0564188886292932c9449785ff0fde2d4a4a1cb550fc62c9249ec1fd125f24bc5a7493985c218862f68620925f1fe459248dd85c2188245cc00d0a5118863e6874d0c4122d61c6952e9143514c4a348918a46076a421c63b12c51a564a280530ad516b62f4839d074646dca0488a08b0f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d949bb858b0d662e4c51286ad0e9a2a4a359c29322ce22541e08c4b1701185e0fd81f70d660e2c9478e1f18f61a5c5ff8e670c2e34841708a9d1b6a1c8c9bb86ad06152a760fb869703f62ffc10c8e5b153a0f0c4128897080e0df466f4a9d932a3bb40ac826d1b69185e1e185dd153a042ca3883ef0d4a20dc3b38aa122ce09cca4f81e70316061c66f80ef042a185a359c1fb0d66386c7098e1f179e46941db8d4b0c0e18241f78d0307b6515c15e8d8d140a382a359c4910d661b1e3fa8e628d671b1c1ed90b70fea0edc303860928ae1acc15e8db10f72395c653c70112bd1b1e85b869fa34a1fd468e83ef1ae112460fd957483871244363869f04f2070a651c89928e1326668180b9179d325e70d8cb30cea1a1c8794a058a362812649cdb102c6395a646ce551dda36b2645cd8d04de0f5c5554c75814a4df49b54c7384460092638c0e32495317e1eb893a8e231c441494c4b87ca309e1bb8406929f0bf44a74c1d9dda0df494f4c09817253c4a384bf98b72503a522ca452b512fde24e85a497eb13442b34bf189b60b9a5f1c6e1224925862dc8960977f15dc2134baf8eaa36a45d0c75510cd23263fc87ed1c091f463fc8dfe8e570fec3e8929906d91c6e38d872b11912dbe05480c896ab2c440588cf496a71fb45e94b51a34a3502489c7ed18a122f63f68e1683a3074445e47119096244c3884a9f904a240454f4b4f8fda341a5a2c3d30f4a1c8c9bb82e10d5a324a59dc12909712cbe97588c891370a04555426d8e4609b230bc7ff10310ee630b83b911352c961f483e718cd2c5627f8dee94c71fe45314b0384261a8c8434af3a34a3942573ca890c2a2a2a572c5c72816161a55cc9f911012ace2919422955b1f843fc8d0895570fdc9104aa9956602d45c54aa78ff21f846294aa5878a0f0c5ba4aa38ff228ba302c60517a9075e0eb841b2b9d2a86a3880b92b712a7e1e8953b28ba056405483392b8a0ad254cc0b526052a5e38a81da9527082ca7a4a9195ca2b0405c8aee8a8b01342a249f387b627ca39bc51d0e6d2a3e0e494cc86c317141b04169807205a2530d25514c128e651c8686951b0714a9e40c3832a030a4eac7a713a92a2e0b98d54951303548f9487f803e041a1c4c4750711103e3a8840e824f120c09346318f0e21fa134c63104d1115e30884568603179c1804a878bce408a0ccc371033105ae1ee816a9507178ca334a81879a365a4bcc5af0be91956aaa86550cc225e253ec3e507ce30aa3b0c3d704161eea302d4711a11108638f8760883f108420f860494f71434aaa4a778b1a56a253ac7f31a9929ce05c8ae094e31f846c94a6f8fc2371a536d4e5176d29a63f08bd494cf1f847084a6587ae1cb43dc481f8b56207c41188af11aa12c42bf85f494c71fcc70142318fc2381a025c6a11a45011e118804b008e252a524c5e714924dd2530d23f00a5297ea2a81d48cf311b433c44bf835212fa52ec89d2a892966021843c94af410412f902692131ea4abd465588964b8c22585e72aaa27a44568908848319541204a5388962912228c4510d0129460678d5a949f1a4432c86d8949740147c6810d1fa9201607480e510091efe12387be94931e8c2e3930a93ff476caa281a113fd1a763d2869c88a3114432d857092d73e1c8ed848a82af0ebc0ab896a948f17a49e74a458916121c31d92149487457493347bf8ed60da22a2d1b325721efa01fc043007e1512520c06700d64de22acc5e70ab1245e2f393cf0ed2245a4f4c44b11f5068e0d189e893e71d3c4f94a3fa1560ad251ecf8b21b209748574a35a772435a4b9c9730f3128c686c90f304be42ba4bac7b912ea1e4a4f9c7590f1228c24b9c485146a122a131c97313e6098c12e907a92e725cc85d4a398eb2009c3414a37835a356a519ca33213928d602194d49467095c8654a31931a1ee2516c6830c721e4a515c60725bd1bf62cf86fc9453182c30986829403486c2b849f7a6c60aca4f9c9731f0127262458487004e10f2484d4090db1190e15a8643055d059e90581668dfb167437e83ba8fd3353c3f48d4c8d8716bc1c24517921221e200fc01f0a2e1a563fc87f31651145e00f80c50ff21f84596840d85d60e9c49a8755081903163fc87ed1655007e00f957f018a05ce3fc8a0081ab1fe436140c5803e55fc3fc86c30f4a18543aa82eb126a0e741d580c522c62fc42818516818b125c2f380d50b9a176c5158a0f02e6115427180c4803f007c28e87f9139228bc50085e907b6171c2c387bb0d5a1acc38d81ed0d2a3ada4e4c7f9003e14742f982190d8617a430a93eb0eaa0bac49a856b074e0e741d483ab0cc63f744e481db13e650224e4c7250f1e18dc31e82f70561156e1ed85c70b0e1eec35681ed064f1b4475b401f8ff20c9c2ad8a2f14024694a2b8a291392007a2adc3270ff2179c9a0855b13ee1b0a2adc32726820bac49a83a709bf258c208c38d29a10c9e3fc8411064e28bc8d28a0109be007e3f98e031a9a2f4400f8c4e89bf1cdc3d285e7038a0f642e792c90b4a50042ad8cf909be03042ba4a018fe61fb4710432788221fe49ea8503064e145c3f093fb27aa140c383d5591431145e3aa82eb126a0e9c20691a50a2d0c9e20887f90a060f6419393fb0d86173c50093af128e1a6c2298a2b01521c1c3f08e111c0e20546fd47079402) (ReplayFast.packedGroup 6 0xc1cacf44cb8b962514265471587fe52243ef8851073e1c540f5849903b51c5638a91e690334c745e047df8c221b4c4e3438f871e36023e2c7f51cad1d26270837e8e8b05bc10680bf24911d0635586b10c1d1c6e05f92a88e23172c381c7bb233a18fc1db46fd8aee17740e98bf2899726b438d8b2e8197179c06544c39cde1f8c7b28db48197032c0e284970a12130c265454b8fea31da20fc6b11245053e36b814e8813128400743b98fc634821c9c7e318f50d361c98740808f0f742e793b5008d0c963f18e66864736c43ef8db48617533c8fc949a84e72e4c6788d1d1a32281468b400f801e085470087ef1c950856007821503ee318210ac00f1c02525c00782151c021fd44508e48842b003c7008d1107820f9c0fd8be50fea392410a8d5f069a4fac6e98e410526459c44a840706ee331a10acd11078209c494786b31ba6390400b82931b3e21147b2872326ee0e34412886b0b4e1a6c0e99551064902be07a8024801f02bc3e0800f1511062e0ac816304da36320c2c18d1c25020e04187a30192322c14840ef871a0cea007c0af021607dc0fd8703189a2f3c1fa818b19660c2c07782191c16003c6e081850e460e342048e13031a1d2c91c41859b82086470583db1b1a0d5417e8c0f2bb6384c38087bb0812162c2c481af13e615ba007c2ef001e0ee4071854b1b1903be15d8bcf0b72177c1fa8a3b0f46340c64c86a529da0f34041883715421d9c8b3826f04e6084c10a952d03d2363402c83d7155603bc6e08819030a1ffa185c7c1216d062e0fd8703179e07dc626834f015e1f046a586c907de340c65990b703163704201830b0e460e3420487111c250c2e6e082191c160f6c3ce8d8d181e0f2441483231c2609bc0d789f30bce1bf42b7418b9a960fbc68182191c160b8451d838b113a384c0c58d8d03874ddc356830a8317146c36485b90bbe0fd47768163106e20ec8b3890d03860fcc45d952d0f8a09dc0c3818b0e8a1d2420f85308647086470585df07ea0bf47768163181e0f2441b883b1c26459c486887d081254b43e28701064510261ed84088a97152ca1c445188a21a1a185c72307160c2a49cc3c318391c0e3f180ae8ceb386c6e08cb306f619d46a58235148a181c1278703217a5324343863b1271291670d8dc119660dec33a8d4b046a2914381954524e2384c3a191188e07386c659837b0cea430485e87430e061a1a522d3e124da42f24bac3c925e50e661e483990e1252b2401c39926fa0292381c7031c251fc60458024881310244ba474d8ae227f4029919c8e170b74a7f47038a1a024c22588fd14891b362868a1e8c2f1434a63459385ba540a26fc80b1a163acc1ce92892a5510460b681790049103e8b3957c881b1474572434da3121d5c8ee838b0b26162436986cd081e076c38f8ec50f6d02be0fb81fb069e103430b84df1c3a313470f8bcf273e352c3df8dc1015e384c1938a8b05d61d5449a83a707561b2c06b86c71c16174434e852312c602dc2088d8c816f0f443868eed11de56aa057c3f11c3a0f442ee8293031a2114423953b104a2404442815928ba56ac05b80af15161c0411c8d8d07a60e3445a874d067108e61e8879b05fa056c381831b0e16200c1a6827904711efe9478a8a89bf07ec20686172ba6137c54446c78eaa3b1c440869f835e1e4a26fd39f03ee1a7c2bd8c3f15161fbc175893518f235cc6f283a70d2e36cc9a084de8d2f0f0c1b88407112a225c8b388250d2d1a7e9cf83c303ee1a7c3f78c791cca35cc6f2829322ce22546258ad88d3f4a3c6ed46979dda39643df8ec68c2f185c3638e1e8c2f574c30b91a523e1185e3f78d1f07de35ca206c1fb0c2e179c34b869f1c3e2f3c6e086c7081a386c19389d31c1608a45358d8c8d8f2f3c68183ef296d1a7e30b869703ee30fc363869f0fe22dc46da90b7144b4d04391838d081228925b8d0b704322a7672d8a979dda209444b8ead19bd1fc6206950d0fe129aea2b8a930f9226563af8959131a47ba3f8c32713a610341e181f7187e29ac3fa8db128ae101c44b882517f2265405481590fe22a4e365862312c625643f247f1864e179c3f887c894d707dc61f830d06fe1fd41e18c93253e26524e9c3db0b0e1ab415e427d84fa4eaa3f8c75f0fe22634a7749398a1a024cac0469f8d8e07dc30b8697187e1a7c6f38d2114d63e6234fc6b30d3d1b1e30b81fb17fe1b1c20695748f7f060c0f3858103311b1e0fd87f517f61ace1758755126a10841ce878f25121ee234bc6970af6387a34bc1a103ee1acc2bd86970d8e34843df92690eba114c4fe89468f7f15ec85b46c78af606841f78f99216e35d41b792690eba24a43df844b14591ace0fd857b17fd185e0fd81f70c2e1acc6268e131c3e2f3c6e091a51a960fbc68188a11c3626040b28e0b11663632359c1fb03ee30fc3598a930d8e228463d8de71cce0f0c1499167112a504a450c2e107b6514c49c88a1074e1ec48f78a970f711ec62c586ad131a1ec44e986fe8d8f07dc0fd86b30d8e42dc8d294e3078607dc3fa8c771bc60a4c8b388951896336a549ca931a32399c1f791a51ad12a4e5498c7b1bce328c6904a93a34a2a4c69e8ceb194630a2549c3c307de307c67b829322ce22546258c868e9b0e9c31046b396e22ffc5f98bc1234a2e8c00b8bb111662fb44c08bfb28a6)) (q (ReplayFast.packedGroup 6 0x32a07bc00715121e9414382f307fe086c2f880f701c251840fa82d102a1086e0038a8915160a1c179800f060e086c00387ef18f22a245458287064a0bca10dd18923ba16242ca82d705a20b6c3ab838b04360b2c25580bf099a49242198024860f001c5448a8b050e0bcc3f78c79060e001c5448a8b064b4fac732831b802e3792183c75723ba463c1c58ec4860b1c34a7b42fb800e2a220a8c3df02a101be03784e884c3003400481a684930bf49e3422da9f63e8a10ac04d0871062e7d5914504c243320c2c66103b505562f380cf0ae9001e0038215019a1adc2e58e7e81e303c4a024125860a05bc9c040d9879a2a82041d397099207bc3e64021892e172c28484c4800f07dc0038d030042001c62640218106008400785cb1eca001c0078e1b216e053c10583251b8100860418021065a003a010c083000e003c70d8d4b0a1232cc17980211b8219d4a9c82350fb6387c0d78367030a413a010c00f000e142424b81fb179e0f342e583d7024a0e1c17f80211c1656cc709872d0a360364116934b1da503662da82ff25de0cdc0ac8701199100860fd8bcf0de20082041c007189a0c1c0aa80070f46003c6c6871503f60f1c70f8bcf1966084c0418dc106aa0bf44a78e13049215647054083800e003c2e5808301b2062c9e0873b1cfd062e1fb839f07163634659800f03f62f3c1b694891c16062c17d81a913ce12cc24c86910d9d03661c583f719661c5470f85df07ea172c6c693b701b2459c0f394390306038c3de948913ce270435584b281b30e2c109908103f62f3c1e3883710d23bb4705872123fa26b4845869b0d560c6c14682a705f609bc16583930419020e0038d8d001e07ec5e78083073e0e2c1fb87151c3e177c1fa836d2912382c776883722ce079c0c189e7248212cc16b849881070e2c38a8e1f0bbe0fd46c6808322ce079c0c188510eb64f7a041c38b07ee32cc10981fb179e0f1c41b88691dda382c39091fd135a1a6c3558083051a0a9c054826f0f2a0d84a268ebf01b10d4e0c6835305250e4e078874482ab0c1c003800f1b1a352c0fd8271179e138470f81550d9237041c583f3106e3bb41b68e0a860f001c6268307216e02b4007438f8a265232183c0070f46003c6c68e1b03f62f3c1c78dc1060e42da1c7c22902ca382c2ac8e12860f001c6a585ed001e14240fd8bcf07e2386c6c683fb060e382c179838f092e52cc64b438f8e821f32183ceed140a20dc7098873148e0c1c3628c708043387c3d18d4b07de38042f385cb092e283c1c780e328724ef401043598196187a197c6cb0f72532435e43259c26260419742738b9e1c0a003c0070772001c2048d11015a07dc003827319ee33ac0fd8b9308123444a7087a3183e0d641928cf086b3172c7b28358864b0f941b88017080e346444b88251dda156468b4273800e102468881fb077215ec13989bf06b109ce1398d17064a0d62139c52b09c209ca1abc431098d053e2e5838705fe56cc1eb83ff0e5a053a052c0a5101a25d2162c54d0f21001e162800703ee0e4a192d4891a161c84187839f073a479c355854d03b61f2c32c878e858b003c27081f70a96001e003800f0b960d5c3f182c5000e003c6da81fb17fe1e8c19283e7152d0e3e2f3850911ce1cd453084550e350c962ac8e5a858b001c00785cb064a103c162838e881f005c261438f8fc6379a162c007001e172c16283579eca39ba162c1fb000e545c0079029058a0d5c1b6c38b291213aa0e7c82529da073c2be897a86af0f9c3f18a9c858b001c737420b84161aac35887f712b21c743f2420b8b96528c31989230e5a1b4c47c4007800e003c0fd94e104160b14270835706cf17a42e587a3092e14241838a0f01ea02fc954917d0d562a4c50e43578f461d241ab855907ce101c44b8825112a459c0f4857703a61fd4649435781c60c1e2f485cb0f46125c284927d0e6a283c53c8455017e45f44b189590a4639ec34e42c589c255d2105c57b000d056e9de924a829f1c740a781eb239e1264123820a800f003c0fd94e1000e056c2e583d70f764674396871d0c461aac24b85ed0a12076c46787c882b7003c3a483e7001e101c44a889722ce20941c788191dda02b41f385cb092e17b428484e10f8a0b14071927d02b60e8c4ea89630d6210bc26242c5a2ce527c6b48de104e2103a0adc9ad0bda172c93e8a790da225144b181ed2b8e2752003c00f000e0f5c3884007801e02b4003414f8b96251424c860e815b17b407c814e800f003c00380ad0b96259c284917d076d02b61b783fb0b961424388839f06da0d9c08f87412551001e00784e107ce07eca708407112a21cc8b3800f000e36b469685dd293e17b4284827103ce038c53c818324fa0db4183400783f60f9ca7084070922225c412889510e6459c1a081bf06ae038ca4f81e903ca2a146b485810dfa09c44bd82c502be056c056805f000d0d5e00781fb07ce53842038491112e209444a916706ae132c0f385d30aee17744cb8c8d015214241b6927d0e6a223c0ce86d108b1132e1ab800f03060db61d1839f07f6172c24b85ed0a12139c53c91db06da1d0442f891f25a90d5e00781fb07ce53842038491112e20947768897104a225443991670bda142493e8a790996359464682710bba53f4183c5ed092e0fec2e587a306ae2514265872b0762) (ReplayFast.packedGroup 6 0x26623b4c7ed23ed1d5e55190b68c671714319429b81ea0a6a3a4c1c7128117f63a78ab286cf0694696427d861a0d9a05ec0bd04f9087e021847511ee14dc035821f0c8a17f421c445787b2115a3a2c21321051cee081927c8e572aa45dd471ba186448494090628c1b176430647159c1a10746fb40c99b26032465c432f8bd2112caf0832e8c2f022c30b4713810e24d2388c6a31ca51bf624b8a488da70a9c06543578a120d5a364c50901e603d41ab820d085214848d346b7892e283c1dc4125832604921dac2fd2b320a4a123c2e9048e0ed234ecd0b073a1a720cec38b033a06ea24dc1cb09350b2e5b38c15188e0fbc61140cb87160b2c1fb80cb00491ab65368dbc8d3b1c8440586210c82152234bd1c91a25126e2e285a509360b42348ccfd0d42341a33fca9116850e3e3908093071e10a428995870d62241a1ccc0b905fa0dd41cc40a585fa0dd405243139c220c4c70c4675825a19fa319c1c90a4213aa311d1730405187e70b818d1b89152e0ba83d5038a0bfc1fb854b1d11012e0258d1484db0e341eb87a30c0a09b230ec98116190cde19b80570c09183e54c8b6b1831181617f824b0be21042036c06d2b2917c60e5889a8b2b1c642ca426984d2228c0b445eb8c0a381a2edc0b316a9175e26c82e68ba7144c8ff45a9a332208220fc6070c12107a126c24d12f1165639381eb01c11606232912e8afb3ec47b485551f41152e93187b489e744a42aa906289db182c303877286af171424b80f501e602fc1ab802489d71e942f684ec89d313fc6fc44e78ff2244a266c7f31a09132e3fc87f3189d13164ed86828933023c3f84367834a12641b344ab926a4d0425544998ff2126449e88bd22e60cb45e687d109870fbc4508d0089334d04261838d098a035424c8934898b0e343f087f90e462894a2c92c91a1208c41f78bd489874d04218893509570e3424cc4ab28b10ee628483b8881f033413e84970a12239c9fb95a7004a114c4d3432f93c614342cd832e86cf069407e836707e71fe44ce43678be62a2c55187f90fe6313c1f981fb17a20d9c53183ef1a0a0c9ca2b8a93132a33e21f9c01f1652341407685030866268c5e880a9277d0f7e06682b28773112c0498e9f090e03d407983b8860b13e458a429b8bce14249ed41a5834a1fe4693422587da063453f41a58fda069414d822506090ee62168024865f024c4214225871a0cbc3fc8224865f1c8c7b28b4526ee0b842c483a70d5a1ec42a687910cb21f2214dc1a501fa0cbc14d83050ff20f5c39187bb0b960e346738b9d1a8a1f84a388d51106e26fca2c916721090d8e2798814865f06948b983058ff2353a14dc7f9184502861c382ff07ae07140ba894b1eea0cd438980a1053506963fc8a7481fb07dc07e87f91a4e089453a81a5060a0d620d2ca7515e207cc5ce832f1a8a16ac67383cd0c2a0bd408384330baa038c0d2432f865e0cb41acc7ed1a9d0cbe1ef87e8849b230c9ff42258fc2354207ec1f701fa1fe457d822501fa1fe453887f90be606444e888dd1b21089607e87f915f603f43fc81f314e217cc6768ba903220e4c4e886a51b2213846c3419b816602c467741918fe6363a07ec1f701fa1fe42078191116617cc1ac8a8a83231fcc0cd81070baa17cc1ac8b291c1a140c0f98bd112f2234446a88bf10462a2c24c819114c60b8c126419187a6100425c8183032206a40d78f090e7a52bc31183b906720894181896281fb17cc20787f906c60cbc17f92dd070e03f454583d70d4e0eda197c5f303360d8c0b983d709320384a308623065d0d8e17a819b08020e340f9836307e61c8ca308a230c410fce0838b5307e60312222c7ed1c1d0fcea2a85a90baa069407185030be650844e88d06834b17cc98d957920063e2c05481110889066e1fc819b034a17ac27180e0834b007c17a8615034a55dc2f981f307f2038c2d484b31516131426583ef09860fcc59044cbaace33ca262cad70866320a261c50311e112ce3f98bd089571c9c4b1449987e62a2a248c53b0bf910ce2819420881f07dc207443181aa172c204440f8ff228bc1c687f9081e07343f08b2d0a06035420488b326ee1c8c2c4858d0b96384434d8231270e0e4c684801f0bae205440f8dfb022e038c3cc8a4f08ed10be5049066881f07cc53444099eca03521efc3d707bd069620092cb148e1da40d2915d13e90fce1eb86fa8773549c1dc833a87bf1bec55143b9835218721c9c27115010d66a308401071a0c9631083078e4e288a182c40116890b462e2891a843b0f9c49c41b7811e06dc4b4400f83ee003a10dc87513aa27c2081c4970b8a474410e92c28197064ca3a400f800e040c56c80cb05de003c0668a891516387409481fb1a9631346c68bcf251e0d546e0821b05fa384c8c985e90eaa0bac70592090752286c2e2851d032a492448d421b87e236341aa8dc103eb0bf411a8293031a54820a8c0c92a360752081c0cb000e340c5458a89189a36340078129020602b46a54103800e387435187a5037e0f2c3cd827107e24a3c6e082fd26aa222c42288ff05260c1470989191c15032e00380cb28f903de2e683588197001c5458a8901962ceca30956d03061cf43f781031bc9032e07b800715162a2400787ef1a3e31e41778d7301964a3c6f240cb800e0f9c3d280171cca1a5c5fe85db0b9a))) (q (q (ReplayFast.packedGroup 6 0x35340e185c7123a341421980e701c6534c6e1416ba34a17cc545810125924ebc31f85cf038a132c075830d004205ac083887f0fe61fe46a68d05074a1bf4531416b899603ac2f98a8b02d655fc53184fb0b561fcc3fc84151a9905ae2a785f31516040496485cf038a132c07587a50fe61fe42818d4d1a0a268c1d280a914c605ac4a585ed092e13ac24893e882971fe425940eb80421a52073c3eb05fa0f240de93ff016209c441b883d26da21cc43785850f3e1e8492582c70516038c07380eb040e08ec25c82170306052a108d1fb0af229fa0f4c3c9061a084441f95cf03d1091617e83ed06a506562ed872a82071d543cb410180424762068c5f30f7d03261df95c0817f0f2405c86a502a100862f980bf0eae1fe40108101017e1fcc1468d8e80431fcc05f80210996176406480d10be62a2c2e5810107e617a43d28bd10ab21adc2e981031bed00862f980bf151603442e5830d02020fcca30876501ee161c3db933503de008207bc6b10d562562064c0d10be602fc545810107e61e9406440d18fe602fc2f98a8b03f604041f981f70996176453184f917a246941938d4d07de34144e981c2817f1fe405f40c987ba03da05fc245032a040405f80d1077208c4538827d22e622cc391937703ee28941c68a6914ce1a6c5568799017203e49fd928906c629ec3f08dfa817f034412281950f460324a4485cb03f629a40fb84970536179c2ac8aa727f6283c53380bf1dda39fc41b86ab22ce0ca4189856f13b62242064c24501a2065411885ab03f629a4064821914ce07dc55393fb1dda20dc412916711a60c4c4ed89470b16356c18285f48627060c0d081e707da29ba064c0d1046207ec5348aad28e220f443780b9061a1f8435280c881a30914175839d0eaa065449a82cb0626214432c80d0862709140ca88a10d650b2e17583a70bfa0e743aa89350e9a27f438f87ba851b469413e42458ff2040449e819509c2040449e81950fa207ec4de84c31799065608085f3151209149f5819504fa09b63fc8428832b1fe413685f31512040412282eb07c22b9c27389350eaa17a40ca844503f61f14306818313fa15bc291852512c6142414d80bf22f909b62f98a890202091457384e70bb224d40fd87c528a60cbc36583050d861b1c22242458ff222f20c0c18104260e5c3d841e9863e5442080c5f303d21d5c0f4810103f6175406a87f90fc22f542d782450772364c118826d09f229bc2fa88d122ce0a4c3dc424583d20354122830f0d3608640fd87f90fc22f542d781f7154e0a341c7836d1bf629bc27f8224851b07ec0f487f90fc22ab45ea83c90b5e08c405c8151197109160fd81e90ff21f845ea8a6702c60c342d780d50a9e28640b9883d107613c427c86eb10de22ec11883132afe172c20d8aad19722dbc96141e9a34a04020e1c5af070a174a0cfc3851c1d040e27f86c282031fe408081fb0be61f8408187571aa22f540cf81c304320db455683ef0461070e3f081fb17aa070c11884312afe0ee40b98a19155a0f24375883d04e221bc14682131971070e2f987570fc207ec5ea83ef09f22ab40b982e10385067e3f08103020235440fb8aa703f629bc0cf88b31b2607d465c419f94de0a4c8b388d1108a20943f08bd50be61d5c50c8431048905ce5ea85af0baa1c1a081c7f3020207ec0b98d4d17a207dc26585ed05960fc46e183fb076e1f34081873d1b1e07a4405819f0d6234141f78e0283d316bc2ea85d30a363bb441b882522ce22fc46981e90aae17d4071843f09e213e439a8a6285971fcc0fd8bd107d60b2c4598d8f03ea32d2165c29322ce23440c685ed0b5e1fcc2ea85d3181e48e42fa8d8f0e7a13e43e48a630d961b442e5876082e74a3c08081fb02e607dc27088a105961ab4122869d036a137a122c5af0baa17d427c8d451bfa36f41f8851b031a303c8fd8d870e7a13da0b9c10103f617540fb84e111422d9c5e486ad0b5613e42fa4103870e0bfc1eb8a650e5a133a080c5f315121efc0fb84e70f7a0a4c4238807108a20940c683ed020607ec3e285af14fe1fb43fc81fb0f8a05cc2f98a89076213a40668245088a17b47768f0908521cf41c681010f9205060a0879283eb0dcc0fa41418e32258a081c5f315121efc0fd81f709ce1f142d787bd031a0fb40818a7f0dd61b9437690f521ee393487941038be62a243df87cb03f617cc54481f70f7a05040d2827109ce1f14a2a85af052621144128a5f0152459c4688895108e201c4248877031a0fb43ef88c90baa17d427881290bda49f439a86c5020610fc163855d15360d142038444828307ec27387c50b5e0a4c422882514be02a43e587df119217cc5448c0f002e11140a081290bda1cea3efc4e70be62a24a38883722ce0a4c3df87bc8f971fe45a747bd8ff21ef23e2c7f916a507d61f881f48d5b23444699167104a0a4c35647bd8fda37122e9c7f31c1910a63f68d90877310c453843b189f23812006c00d07710d862f680cd0a12171443a863322fa1abc1ab854d24fa1b444b1821b07623f72122c0930a2610a41b085d30992561c38b8244801b003416847b983ee314a24dce9b12ad02be05e80ae85a31494528419f87b6171c38141958f4a17a428e8ec7032a067c24d82d08c0b0e1c30245db8216176a218c431154510262048aa28f630f34604479189fa) (ReplayFast.packedGroup 6 0xc3a0b9c01f000e1efa0a7c01f0402001a060c01f03fa03040a740c383721e62060c0c100fa041c0b983dd0186276c428417592122ae20a7c04502e9030600f80c103fa065a060c01f03fa05cc0608045164e007c0fe807d029e041a022c01f03fa01120a7c713029d071625e933e838708b40e1913908d644820e1c46f2855069600f8196833f007c681849f1b1901be8d1806f235d052e00f8d8d1c3a37041e582fd0a2d030600f81fd00fa041c0b9819f0296173c06089dc833f007c0b981fd0036065e022801f02eb2c9c3f78b588297011400f8b2702962d620b9c1fd01c10546879878321b105363a8861a80fb07f403e41018efe452a07dc0fb0fde1f5471140fb9ce61f8c71040d58fb61fd4712407d81aa1fbc03e87e301a901f600f80e100fa55ac00f807d029a01145ad40e1803e011407040eb803e370470d81651899038600f8b270143007c0b9407d83fa007c075815100fa03ac050815101c2007c3f78b2681c345cc00f89ae8143007c07580a106ce01f457a40a183e603ac050819701c206443ee40e1803e0c8a050c0eb014203ec00f80e1003e065c08081750323007c03e417596b222cc5a34101803e36c45828d8118660dfc3a1834d020103ee00f80fb01d6038607089bb003e26e2070c01f05bd028607580a10322007c6d88b051b02038461940a1814203ac07d81970f5614ac0e2819f07aa05d417f8f75070e335c667861925b654d207dc0eb032e03ec00f807d02e71fd45ab40fb803e36cc1ee80fa814303ac0508173003e1eac29583fb05be0f640ba82ff070e3a2466b83651ef6544c444419f803e52820cbc01f164e01f46c640a181d602840b9c1730323007c03e8acb16ae260458b4173803e36c46c089811865028600f80eb02a2481c0504151803e011458240fb84e61efa050c0a1135d03ae0f980ea810b116c04240eb81d61fbc07d414f8fc62d6a0a5c7d916b504061f294c12a3d03ee07d81fd003e38b207dc1fd01d61f8c00f80eb01f6011456540fb803e03f407d8017162d03ee07d80fd803e011207dc01f07ba173c3818b5a81d707f406a40e181da0c2a06ac01f008a2c9a068c49724e903165468106814f4134561409d87a60e1c2f8860505fe4bbc1258c72808f2c246d19565176900861f58238803f17cc00f804701aa1d5c01091730ff229c2010c7f9003e03140238aa701fa0ff406a87a30be61d5c53884090e464ddc2c4858d071a0084170874904f65494a93830303e203ec4da81970552029a010c04714d2007c04e8503018a2a9c07e8021155a08ec145409d808e008407540478ff2031400f804701a2053c04e9173185d034606285f3151602742654047a34a011c080801f01fa0842023c0470202031400f826d12261f2c0e380fd28c203842ca8625071a288a023c0c5003e011c0688b66808f053c080815126ee1a6c0a5801f0726011a0a8c0c5003e0344617414f818a007c06889128297031400f802101a22b0a080c0c5003e034426540c58ff2007c0628a710be61d5c06a917302a103ae3f08b2c818b03ac28180c481d71fe40a780eb0042078c2f98623004203140a7814b01d63fec080817327d6152c08382250f7905ce00f84150349053e00f826d01d6078c10840c581d6007c01080c5234a1fe40cf81a4829703ac00f802102960cb4062810107aa17340ba81e10152268c023414b81d6007c270826c81d703ac281814b14c616ac00f80eb082a011a0a5c7f90be62a2c00f817307ae172c3dd871d083e55fc01080eb0bb21334126814b02ea252c05489a3034a082c0a781eb020e54a439e81c30fe6370a0b9c7f90321054601092a081a3038436b80fc808f46940d2401f81a203543fc87e10042011c556801f127a175459685f30eae0864533957f046213ec3618bd5275e173c966894727aa0b842fa88d122ce464420a82931aa229bc35d8456808f1f843fc80d1197203440238aa703e6084c01080d10ff21f845968503008e2a9c1e385f30eae03541868a690b5e02c44788151042e038c34d8d51061e0ff40b99203020d011e01080d10ff21f84186828701aa04040238cb905f21d1214dc65f06d104060f18100851b423467e428baa96041a13ec7a30b8e2a1a122c371019108ee2ea824c842f16bc9eb93fc83d30afc12240e787160a9c3cb40d1a34a1fe406880e7004207a410884010a06228431082f50e3e51842008621004e038410b84dd21d5085e25c81af0f31084601085f30036080a0f4c0d101ce0084578819f803613844508ab516420fbc57040d1a34a034410894610802039cab681f30f8a16bc070802110fe175406285f32aee1fe428187ed1b8a0bf40f485af033d07a63a986cb0c42220401389cf06de2b6417b81e9110508468d284e70042034406287f90a060d644d180a902020f6410893a5082908462e4941881a303440f98021018a140c2f98ae7020e17543e5824d0f8903463e583c701ce03443de82fd234a139c3de83ed004203143e585030ff206fc17a83590bda36641d282710422212c464839b0d8a1b8477987c91df6141401386028423366407683f102b5070e1f6818d042105ae0df83b481cf00842f98a8b01d605ac04e814b0b5e039c083887f07f2038c3fc85030fe623c468240e7a34a175407585f3151605ac04e814b01c21b143fc85030fe6)) (q (ReplayFast.packedGroup 6 0x1cc4293917082c302f4066805301e603e42848129013603bc1e9800702c205c402782af051e0e341c380830d0e54e40bf4171817a033407980f501f2142407783d31dee295401281e505660cd49ca81af02e107960fb933110ea049431984030539058605e80cd00a603cc07c85090252026c07a8497000e131c2c581451512290c91a802522e206bc51e4129817a0334029812301e714240a181ad09324bb48b881710b1622b41c4828481df02f40bc816d093202bc0a1405380a604a407940838a2a1fac189405380a6020a05dc0071511020e2848007025203bc93e405385de476c00783d3019a142405e80070cc602ec02984c924d6058415b83af075209fc36c81e5036a020c19e41e59ed62b620b0c1f705de02f400780bb0a1203340298e7f0b22163c2c584c910ea0f4c0038953009e0a542278a4d082200948b881930806102454541458fde1452029c2ef001e142405e86b50d5e298402981610289058e1c68a8a82c349ac90a8ebf298e10442044145801e001c545838d0e320b12079c509000e1cd4077c5ed151102ee049808b09324bb490640ada6620f7a04dc00701360d5c3198a88813703d4a1e8129000e03cc071839b015a026c54440ad83ee0e3c07c830b07e2001c11681fb065e0f442dd80cd0a12125c26484c70d361ad4357858b0b1202b442288250176074c155815902c62a24545830328a627c2056c0e32872527c0f282df0726060c4ac857509c633e204dc39b03ee0e3c056830b07e207ec197834f019a001c11684970bda1e9404d82b30d3619040ef84c101762114a4f8393141e148c4b1840e81770f442dd88251202074c77687af151605641b2870101dd026e1cd8007045a07ec19783d10b760c2c1f8879b02160a1c25083852662471c00681450726177428d949f108a21241a98825111a21dc0e981d50136058405d8817092a1fec3468279046e0b3a204c3d3116a258c181c303071a54ca0b1c32f02b20d94075816307361714a0343fd8902010c21d42bd8cd6473200fc51d0b821e8c2f08a110b0e10342d286930b5a256415e88670cc64aba007c01f001d001e00f8006869f007c1a743fb803e543a1fcc01f162d0fce00f8af487cb007c6b943d5803e2ff21e3c01f164d0ee600f8b3c876f007c6e543b5803e37021d8c01f1bc90e9600f8c688737007c7054393803e384a1c7c01f18990e1600f8a3a86ff007c70e436d803e38021b3c01f1be90d9600f8d8c86c7007c6d94361803e2ba21acc01f1a3d0d5600f8d0286a7007c659434d803e2e4a197c01f179d0c8e00f8bda863f007c55d431b803e2b6a189c01f19b50c3600f8b588617007c6a54305803e31e217dc01f1c650b7e00f8e1e8593007c5ad42c7803e38d215fc01f1c610a2e00f8b3284e705d48b5426d97a602cc702424f9b1e1fbc6db424d8fc637c2125c7ef0fea300207dc0fb01ab1f9c06a423b9d4e510211cd1e9009a2572118c63722f108b600f82011c39089688e933f1fd1082e3ea8c5083eb1e9c3d481da810f19f44a8808103e6021c2858cdd0c42218c2c585a70b860e9c1ce83a907c210044f18225041608b411881f504022caa0fac201158625c417b8ab516422c3405381f50bba0fbc0c6884515f62a7c5704231845a082c33e8cdd0b1608942858863010e020433d81f3049e080417b94ff0fde2c6a116c2010a16218c043822b95ba1fbc56b420b8cfa142c431808703e6080410542258c420e9ca16878d10ce1bfc4b1420b95f21fbc578408799c619f44e68086830308d48594087810e19f40f9820b1846082c0c080870cfa07cc4a88cdd0b16170c4f18b9d1a9235146a78213913209aa105c1810416021c08580810cf619f40f9824f12a2142c17b8c0b188e08d427e90ac8417082c0c080870216020433d867d03e6093c4a880ed0a1633742c589e305ee25c42ee949b109221dc1098235195a1e445be4213a15a1b941644181841619f404381f3010234d4043810b0102254433e89cd19ba162c4f18c39176e36f44b885dd0f21021e04089510cfa1fbc0c080870426375c1058bc513c203b44e68c428427082c04381810fde254433e82131706332c4f080ed139a3042109c087030219f40f9810b05ee020433d824f12a208d4a7f942d10ce4d4c1ce83a9042645e41c68a3e84271afc85986eb0a1642b2043c67d03e6042c17b80810cf6093c4a885ff0422218c043822b09064d3408580dd1fa6084c5bb80b516fd084e05880b319090656085819483031fbc33e81f30102254433d82131912350469c85ff0422021c6928ce503022e6a109c20b0425021e2f282112592021c10bc7870f91084e33e81f30fde254467183e3191e2e9c6b1837728f5082e2e18cdc83e707cc10542118b82251a105c3ff26a507ce4d293e483d7007c5938b1706e22c120f0c39d260105ce035845881d7007c0e381f7189a001c70e879b1b1a2f3c1e48e131a960fc40f080eb1a0609c40b9816b1b8103ae00f8d8d1c2607ac0b980ea83d7007c6a58e13189a36340b981eb1b8107c600f8dc11a9632cc1aa859283d7007c0c683f10bba001c70e879b079206f4607829302d654ec7058845108e09dc0af83611202221411c95ab1c01078600f81c7000e47d20e3c01f0402001c0e381f70fde36cc7328c7902e60c6a0e3c01f04020bea0cbc72126c2) (q (ReplayFast.packedGroup 6 0xf1c0d280ba81a70e3406941a5914206920f5c20303d655b413c41eb85f60fe41b0831f078e07ac1f187ef061a09e47cc84e107710bee18f836104f20f1c3f7830d065a0ee41f791a507e508de77688ef12a902f61e283cf06a902ee05d80bc842f001c11b41cf837a0efc0e74179800e05e20e7c0b1039d07c693c81f1042e3e82177d0fd0dbe43fa16fc5c1000d0b4e351836281bf0a1c06f867e856f0a1c15b8ae301622f5a168c50f000d07963d181e4859f194c94e42b185621fbc3f18b6085570a741558b28851b02d414680b117910b264d8804d2a8d0b1637386e11f6d0ade05a8ae285632cac3ea8b2c855f16f498542ab8fc62d7a14ec7f50fb62cb214dcb351c4e2f744f08df681e70f6418a40b5816602d407940e183f20382142cdc91772278458740e183ee0a140704295aa022592142c28503f203f2147c04324b50a160fc81f70c2a09e605e83c6846f469454442358fb6314a117c7ef16e9089e3f18ce084471f8c640421b8fde393a10bc4631f51082684d90c9072a3dfa0f8c46f0b0107963d280fa83bf1fbc17d41b78fc6300a0ccc7e31809064e86290d30aaa41420c0c39d2ae105e63df8a8882e33df47ce825b1ee105be3c9802f0f3105b6322899282c71fd43f78c7c82c31f9c701415b8fce313a0abc387283d0556100800c82a7380c3ed8e06828b0f8c613414399a606a44d940e78716251c2cb86110eb60a6c073413d864e263209bc5c1198104ae86191250586401a094cfad1f020b0c7b341238fea1f8c71c411f8fc61fd46bc40f986b2001c1b040f381e62d8c0fc834c81eb0bfc19b939a81e72e3407987f5172903ce0798b97171a0d342ff8b890fc62e64040820117160dc400b8b9127d60b2c5c382f5030606bc775819881e71fbc5c640ef89fa0b4a075c3f101da056ca8f40df952202c45f5404b80961a9438840d180ae0cd205ec0fd0fc60b22056c30b03020ed2045c3d507860f8c8b4830480f303f456c8007063500360038a8b000e2a24047808b01a60f4c0fd800d000e1e942f6945301a218841d383ab00f2174405e80ad02da477c2948bf703b502b61e980d30c420e9c03c83ab01a2514c2f687a50606102419c81db0f9202b424e81bb13f6169409e812306d622b205ec3d301a618841d3807928a617b405e8409042e0ce205ec0bd082205e421e86170d05034e3938a230f2503469a0893505d6040c4b183a72b49031e3f78982811707ec04580eb001e023c0068007018e0d8c1bf8a8915160bac2bd8103126a51641ce83a9076208c438088270561031e0fd808b01d6179c007808f000e2a243f7857b03e102be18287ef071d022e003808a815b17b42a6849d11e5026e515920e81270c2c11a83b4811f014c003806f03f603ac045d39f1511020e0fd80ea80df001c0b14053800e014c0b1800e80a706bc0da81b9001a001c041808b012602bc0298137056602b49ee808f013602f431f86410a924fb422a806e811f18dc04740538bce02f40a19561018e114c22a80250a4a014c2b788d7038618dc34240af800e00340dc81af010606d408f82b3015a4f7405780510c82026e4fb9179073a54ac05d408b88961434ade86cd0916047c11882b2810706bc05e808301160b4428680af2b79022e0418057035e06d40dc81fb0bce003405e8007237a024c04d93ed0386115426881370766009454792ed0a4a4f744fe8157073e190c045409b8c7a023a041c057035e06e40038223044e013c0419581011e070c049c2fb0fde0d9a047c4c50d0d020e77b81af036a07ec2f3800d000e04ac286808308a61344341808b241227f4ae8878f1515022e2b385d10a921bcc3c487328107179c2b6892d0a46258c544406f84120094159898500a1019626885a480a714949ee8157073e0ac2006c0bd00de023c24c80830612003406781b327b9003605e806f01060334029800d011e0194305822f0126022c309850908b2026a049c4990a4e022c18480d10c26182c341808f000e16242f68285087604940b791b90ffa151c28a87170ed1020e0068053019a142404989f1272e020a049c0bd00de1264047800d00ca014c0668607045e024c142843b02de148406f80ad873e5642049c06f011e022c0068509092e02f42c58093015a483409192aa81a306c40db40ad8a1201bc2c4809b82461cd2049c45302aa1984ad3406f801a019402980cd03f61424003814301f203ac2f3806f0106024c54540839dee142410d89f10105024e28484970c0e27e43ac845313b61ce404184e52b4e06bc52787948107033405684c880df001c545806503f614240668053028603e407587a71dee148c06886130bce026c00680bd000e1d3c2b589fd09c606bc0d080cf00de034c9078f87028900360328053019a142405e8093001a050c0e3809a80cb014c066850907a603bc094816100ca132435a848d2b0e27c4181868080cb02f4066805301e614240b086c9025203d407c80ef07a63bdc0fb8007085a10ac52a802502e2015c0f289fb0326054c0418ccf00ca078420185ed03bd01961e9954314b627940324083817a033402980f301ea05842168025000e0f4c28480ef0d9229540fb8ef701f204a4215817103ca026c309830301061a044b541e5892e0e1c0d791710b16149c95489f1053a1134272840282e30cf419a838d035e) (ReplayFast.packedGroup 6 0x3ac54593eb13fe003c03c86c500da07dc72682f300e608b418283fb07ca03e40df8ecf216609c41e0838d10520b4a039c0fd0142001c5458a8900de4fac179800f1c9a27fc175857b00f21fbc06680ac80df01bc07e80a1038e01bc039806d01fa0284003800f00f208b41b2808f1c9a4d745818354811f03f404780a080df01bc036400f80da003c037c0fd00de0282039c0fd0142001c544815501e1003e0bc807901fa02840038a8b1512003c03981870fde0e4c9f5875514ba024c0a5418780e605e407e80a1001e01e40038a8b1512260c9f5875514ba0fec0a5c78f216219dc37686e7003642b48598513274101ce0bc80fd0142153c0c381c70a9e01b4075836f01fa02840fb8007045a0e3c1b2839b031a16cc386807306da1a840a5808f033d01ce07e80a1000e08b42d983650e1a01cc07582fd001e01b40fb81b10d361b9c351905706aa098499983de83630d9438685b306de25540a58905033e21f4a4c8933065d01ce07e80a1000e08b4036800f00f20dbc54485ef2202416c0a5825b036201cc1338f78830f153c0bc80fd014203ac03c8007151607dc0c3878f0e7a073c1c7835106c9073e07e81c70141061e07e80a1000e2a2c54486270105033607e80a10fde1a8c350835506da03340f040eb81fa028400383b50fde0ec2036c0fd0142001c5458a89251e01b40c387ef001a0d5403c86a301fa028400380eb05e6024c9c290b31c9a56bc3fe406d81fa02840038a89001a01b4078d1a505e501b607e80a103ee061c3f7838f000e2a245458935072647741da818d07da00341aa80790d4602f40df879b00da024c2f682dd216a42cc37286bf0a1242b2036d1dd076a0d541ff8e7729b203c4a94826f075e0e84141854d00da0d940cf824880db1a9c39384112b2e01b482c419183f60282006c0fd001a02820c3c0fd0142003407e80a1000e2a2407581790bda03f4050800707620f94116851505e61c2a0bcc0fd02f20282075c0fd042e0282074c48b03e2006a064d3ed003502fe0c880a08177107400d40a18182028200dc01b03be006c0758df9017e37ec05d8df302164acc17581868177006c05f8dfb06ce02ec04080e901d6373205dc1eb0192128405d8279003603ac6fc8367049a084c18140c9803603246f7409daa4a0272075c0bb04f2006c1b380bf1bf6073c4598d85079203246f7830303f2007ca0a8c451be620dc2ee9167299603aa0e7c01b1be2006c1b380bf1bf602ec0e7886301d207b46c28c5f05a24aca0f6c01b017e37ec05d8279045228140f5857b1be5032600d943706cd02fe00d87d51bf207b400d8367017e050ca1b80c8817f006c1b380bf03f23112126c01b03f20d9a05fc1ed003609346f980bb04f237c42da83670faa37e42ff832b1b0a285c41b91672a5a060c28389db1bde084467d80bf195509362a787db01d2006c1b3943701921f546fc41ed8fb603a20efc30306cd02c61e680b127fa4ecc2bb832110d1061e3f380e88177006c0fe8366808b1474472401b80361f8c163401b81761fd4074801b008a0a1405d401b8036073a022c045017607f43f787f51ab2073c0744045a34a061c3f180bb0fde38ec0ef804516720cac28780ba83bf02ec28387e301761fbc1958e3a830f1f8c8d280bb03f2316a06ccf99072e03620b3d54708a607b205dc0bb000e077a080c1670eee04020b3d1490ef2455a091c79302ce1e5a074c187049a315c09180e91bed0936a1b82be830f07e415f412384020afa074c123166903260fe87e303f2311413c85c10bfe0c0c6c28def1be60a242dc80c9106e303c8b381eb2a5a060c65580e7017e33ea064c279079203240de85c10bba0b1c3ce824d061e4e640cb869b0402146417d828b09e21f8c5108def19f60c0c2dc932d017e51c447880ef092620dc0748767005a459c40081872a590b1e16381f91bf60b1c10082c718b62ce4a1b8045808a38aa181c201163d084e6f7821318890bee2c59308859717844c342b7956202d45d6419b83362b7a101c43524c2080a14dcb2312be2bea145c2b7171d01161f387ef008a09e4ab289e1104a03b414587e3112e03f414d85c11eca03246cd8ead19850a6e6ac91a51c750a2e3fa812382460a2c14d82788247048c8d28e3882471f04091429b83fa0afa145c10b039a1fd46ab80ed05350a160fc81fd040250dc13c87ef166e31644f68e28839f032413c40eba34a350a064c5ff010207ac0fc8201019246946948c251a86091400b8897020e209400f8eed1aa5032610081f90bca03249598c45163e46dc49782eb0d8a33ec0758106819308040fc85ff10c6032457e8c3101da27842838d94819308040fc808103d60dc40648897104a3bb40e78ac51662005c0a18106839f02040f583710192225c4128eed112a459c1f5820103f2073c142801701da0b2c083428598aa4e6460b4279864609e45ef828517ba17fc5d5828b16d208045e38ab707ce0bec5f0808103d646941b880c9002e2e7c44a8bd901da459c165ce7505950bee3f18bc6851707e419142858fea2f1a13cc7ef178d07ae6dd83b704f230ec0f595e684f307e41db42038e3e4b420f5c3b703fa12843f18dcf03d62c3c14280ed234a34da0f5c201076d069621c8853086d045606e8114817703f4145407380e619948d89529278502861e380a103d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4a012c1a1001a080401280db00ae245c0ab868702ba03ec2fc85070182179c492825b11be0bd410f83030372136cabc82aa84b70f6c9c8919d131a1bcc4bf421f83ca237c17a830309a23bdc2b3877d0d2e3f4a0aec20104b60be402b800d0a0e096c2fc8025043e24941fb81570d0e079418184d123563bdc2b383a102ba4d3c9c8425b843e003402b815703ca17e40d080db0bce02741ed8737233a15bc3b1898c843f068402b8157122e03ea0abc1a101b60e2c3ae8a2d125104963f18d7a823338143f18e5281b71dac1564057801a179c12d85fa804b00343a381190ed60684006851d01b6270c2de94bf024a08042f384d909a207942b380570396009410682c9259e07bc921857305f23bda050c3351d09015e02b85e1034205f428e854726f2055c10f92ce81032c841b1808115fe04d41b3408181021fd4590408196422cfc1b28ac701420db45a1808101ae2c441bfc01706210db63f18b2086cf1fbc5a0436583f202821b1c7f5167d0d8657087f515d50d763f78dec86b314ec99b404d896a013429f93a885e7448c8a281b722610b961d0839d05ca137417943579bd21fbc6e143559c1a1fbc72e435380c611221a6c34d22390c1618290e8869f0cf435087ef02c10cf619e8b5c869b3e8c0e1912a867b1fd40b6433983220c5419bd1e322890cd679581911e710cbe7d581cf2261088e3f782228417082c6294235a34a3532100c2010019020e04187f504690cb60048458865703248d98323a28a44c40ee8faa86433eac18fd12303da451218dcfab2246070c898431583c2448a189c7f50435096e2bd831304b60032189c75d034227f2186c0bb1cc1015e02b81a10b1616242b7875d0de203ea185c0bb0a610c260c390f2860b3e2c0e190e4860743cc87281b721d10bce1ce928285df1a2c46d408590260212175c79922d6040c4d842df81763e6a167c4db059d0b4e0e18fe685a3401c80481b720150b3e8cc85d6858f3fb47ef81b71fcd0b1603e81068147178c39a80a32439075e0eb84ae857f042c0bc87d5270d0ade9c6800c856b50dc006400f808610e44988607001d0a6e285800c85170bec3e9428589ae0192141c7db0fea381a13cce03026a361a124d05f2212155488b41858896037a07cc0f903fa0e9207ccc49030a306c5b683c301f22b2412480ef18ba55fc13c4249981a31243f18c6f01f22b2403f8249198a0e920c2c0f91592303462483a503fa2db43f18c6f030a0a0c03f895118ba1a9406c428398920f0407c8ac9074a07f45b680ef286e317213cc249189106161d28377070630f40408c6a81f308041d2409d87ee027207bc6f30309029605080a5020e03dc59080f90df6271430e8ac281f3029408382790a560f741eb829b156903de052810701ee0f741eb83db156a2bec63a8ae081ef028405281070a3624ec4e28401161a276456140a5814202940fe8ab4814b0284a1b80a1014a17042f28b2101ee219c9a9839d233a18fc43184d90ad61bd44b140f7814215ec58680a50b8214ac3ba86f301ee03e48ce872d07b62bec1cc8ae081ef1bcc3b280a10f6626345018ae107de2bc2052c0a10b8217943db800725921eec57d8ab5073a0f6c3e68ae1014a041c2bd80f7161a0e6459040a5814217043dd83db15c217941ce87cd25922ad40038afb0f6e200c05280b9161a1d0459042798e021c243828afb000e05b2137d1a5174909b640d868884b7170407d424d878603ba124c7ef18d908b65b380b3188d07260e581c912d9069602181a48243010c21b85bd0241085e1e982b4842713cc88d41fb88b610920fbc45b084507c622d8446803719dc00d41ed88da006a03fc07f003507ae280801a83c311ac00d41df88d2006a0eec4670035073e232801a838f118c00d41c388c2006a0dbc45f003506c622e801a833f110c00d419b8882006a0c8c46f0035061e339801a82d70fb40b540eb81d644ba057ca91015d024e049823082f309b40b640f5870e03d202dc05b059d05b61168b2a826f18ec1fe4007826e001a060c1fb0181055662f8006826b17fc003412383ea21ea046c08d298d040e31d821481af003417583ab174212ac2f487550f4a2ebca2980d7026a0abc21081230b1649440d792910205052e57d87ef1611048e0d78122826b00345d787550d3d03f6179815505ed03e68ce81350f6d03c63a7897e81d741ac2aa914a81bf142c47d8cdc819b033406f86dd06ba3ecc0868ff281bf3ed480a810d1fe9033616286e10dce405c0868ff6818f43bc17790ef0dc61ba488140bfa00a3e3408890ec817b077406e40af81be3452056c19b056d024e32c928907b6263437a87ba811f14f4099408b8386123400d4083989e1f8c63f407989ea006a039c7f5036d01be3f18e5e80db46cc0b68438800f001c05f405785be170405f405380ae46f499884b51215003e03584d1055e1162006c0fd0142001c544800d01e203f4050800700e608b400683550d4602f43cd8a891516003c8ee80eb00a60fb40df806d00de0ffc73b838d29b20d940cf826f049101ce07e80a1000e2a24545800f23ba03ac49a807300da0dbc0fb87ef0322022a039c0fd0142001c063839280df03f4050800715122a2c007893500da0e34041405381fa02840fb8007015d003e03680fd014201bc02980fd0142001c544806f0af6) (ReplayFast.packedGroup 6 0xc822911320de00e40a3800508f215c4899866900c201a2002c54f008a44f48a6862d094a07dc44f882f031e0164030900f226611ec0024003835a16a4012844b0005001615e80c6800706b42d481b3034600944b681c901220d04087842503720304100854f0ae25314934873d2b1219a41af835b0ec614642cd859d02920014001910920720184328814702d323ac0f84149850225dc14b82e8800b0b5482a400385020eec04b800300b201848e0900880070d04034903f0ca207c445388a9233646ec19f818f000a000c0a48169203e18d499481fb094216c411090470a664a6c45b863f0d1e0bbc8214221a03e1c0418c833b04420a1c06e80ad1f7d05a64d4925320821b6c82140698072051c0c78831067e20ac3ff88a902d2180410281f1213201a489a410f835a06e40d9854f220e418c81e814706f2043c2d48025047a446c1a98061224a063c328833f115207c21a9c383021d08f60d6810f0b52112c012410f835a06e48838379036640f4831814703f208042a790c300be063c41a833f10c222a438d8353021e4c4c23d95a1212e0aec12b823c86a7153c1a9911a86f3418c1a083430b52430a087cf19036640f40d690630372441c78a82010a9e043c1cc8479004a48b42689199212e159c8618257250a44a2087c10f008a447489286df2245043e8038201021e00f41bc83c700d6112c04a43c7835a55821bcc1b3207a06b483181b9220e153c970857106f2446a1c1d2c121c9043e0d682011fbe043c88e84d90ae208047ef810f223a136488d81b3207a06b483181b9220e153c1bcd0e5258204c489090c304be20ca087c4f1021e011426484a90101015e02b837907060ddc6ee437999420de4668430d8d0e074621686828233074408c421fa34a03f2009c00b0026025210dc7e31ca107463f787d51c0d06860e881a12b7e06bc14541a18342087c3b7821a843f49b42b881ad0d0e0ecc2b5852311fa210a10dc3b305f615aa0e8c1a9051506860d0828a81a716d40e8853481430ecc21283d5035205f4354920880f306cc0454045876610cc03c80d3008a080434d830d01420f1c34383652476380c38a894280f3034c02282010d360c341e3821b0102028403c86872476087c5a440a181a60ecc05084150879086e1d984150435087e05d894284370c341e380d3008a030421e80a124c207ac91d821b011601ec91d821f2aca02cc839421f8fde3002050c44b0142087a21ec63704621a1c35c86932b5110ee3f7833c82b7056c628421fa98a06b407440a18b360c341e380d32b52294c0d6821f01420db21e3c3af0a3a0f1c25f9360861b034c1d982b507da10547a040d383f20ecc20a80d70416030406b83b3082a034c21e8c051c4a10ec34d830d056a394a186c3b32aca13f405989e1107a038c45883ed073627a418684ae887b034c21d83b3082a0114060839b0b1a0e3c3f18e0502f213f44a480e326f608c49d140d38faa1fbc1d9841507360e3c100858d07da10ec06b869b01822f5470893871c0e08dc27e8d93129a034c071917926f510ee06b83b3082a080415844258a3a1092022c3b3008a10ce1c7839a814318dc2284045835e06d40dc804507c60bec165878b0116356c9304045876610540dc83b308661a1c050808b24c20ebc0224433837256740d78231143d10c610082f8885b18e4013879283bf43a487581b121c9071e0ef911d2236071c89041df83be44ac0db913883bf06c40ef912e80af38346578e0906f600946df400d80ae003212dc25b001910ae8cf800c834b06940064429a97e0032145c28b0019003e007800c8243048400642eb85d60032212d2cf0019028e051800c830b0614006442399c600320b3c167001901b6036800c88434e44006441f896e003206fc0df00190bee17d800c855f0abc00642cb85960032101c2030019107694b800c8287050c006401f803e0032043c08700191056505800c83e707cc00642118422003211cc23900191046497800c881f2544006440d94220032204ca030019100e4c5800c88034ac400643fd931e00321fdc96f00190fe6416800c87e74b4400643ed8e8e00321f2c9b700190f8e49b800c87bf3a4c00643dd952a00321ecca8300190f564d8800c879f218c00643c7aa8e00321e2d25700190f069c9800c83ff07fc00643b9a46600321dbc7cf00190ed68d6800c8767178400643b18bc600321d7c5bd00190ea62f2800c83f307e400643a58a2200321d0c50f00190e7e283800c873717ec00643998bf200321cbc5f700190e562e1800c87271704006438f8b7e00321c4d0e503da3e2a1c2c4b50a790db6006844b0fad0d9e26c8bf08417088c105436583d601e404040c9891203221b1ccdd00190cd64d089891d150b264818009258d055e4ad815683af16e441288af03ad087e3208a5883fb4cf4159864122f1053e10f839b03fa03e41cd814f16460f6c2e08bcb05923844abf8a031bfa46746a384fd0d362582164c0f90736053c59181fd1796177cabf8dfd0f22351c19a883705120b246c4433587360f6c5018e1122ce0e6ca9681830b821f6c706821101ce276c6df818d1c110b2609a87db1c190ab61cd81fd17961f6c3ea8e0d1c1e04d46c494371bfa343465740f587a6027407a87a90f6a079210fc1f907350576839945c81b71f5470740578a4a)) (q (ReplayFast.packedGroup 6 0x6e486c84a1044306b482a8139028e4b6413490f883bf13c40ef8003256d085e0d9902a834f472c37286ed21fd01d603a81f9034d0056a3780152795083e586818d158507ee14d807683ef0e4c49241f19bd61f8c6e141e1844e32d20ecc1b906d1075617c80b51fa5073e3508c00839339843f78e10838701f4a228304831f0ec42d2418b8cb20acc0c782cd03161b62086c393021a46720e0ca73156906c67f8870f1fcd045608582f1022906ae1008106834b4cf404541a387a206f42db882512023a0c0ea84a30f5d063e15993152129062e13f8216814748c405141698006022a09dc425085206ac064410d873a4d12061c2b5008624c496384390e4a030a044c63701361a0c1e0812c80b70bd403e40539d0a3ce40f68f14807f14741d783b3007e290404a404d85f20bb407e402985fe01dc9e98ecc804f009c014804d039e44ea013c02700520cbc896404d804e00a41978fa68053009c191802706361a1c0178fab004e44c4014904322a21dd431d83a1073e46f48f1909f07ba041c2aa906d035e444418b8089256a4332014cf3f1e7a0e5c0268102804f00a420d83211f5604ec32e805b0d0e136c26c84d1074200a420d80531e7a009c0b4807f018240340868fef01ba084465b41698052016c1d0841b00a6020405d813b0d0e13642688f3d004e13641d08169061e0ac2013c3b1297647bc013885e82d32c8c3f187ef169a2d2c1db919c82770e6402dcfab0052078489d4053871e0e7c96a4029856a00a40298f4d1e3a18ec495405380523cf40b484d12246014c157833680a73cf403291bd09b6136403b8927059204ec029805a82d305a40c58315223d062e0b480291e7a062c0c782af23c60ce48a1418f8592451202dd0a72026456486a915b2096016c8b6803683171634072416980523cf47cf8fb31d1a18ec15a843508720ebc0048903076605a4985402980523eaa032c1330762134429e40538762134429f4029831e064433682012276014c03b818b219a136c1cf84d9201a46f48a682c5213e070442d8861237600b440888c700520a1c06e8fee80a7064489d8f3f1e7a0ecc029909f04ce068c1d7851d00c9068e1d98f3d00a6427c0e28fef09b60e7c11c900d0266410c01481d9229d063e336831e82d313441cd41498cb24a24118821109b21a1c26e80de824f1a847034063a266018c892410f87264672072c3b10735033e35e86b90532083a04bd0f31f160774874406180c2442203ec38921e501ae1a6806b1f3606c47d0406383863eb201dc37d06ee35fa01ac65f0cb6434c89b80351f62070c894803b04b2097434390a5222e0e3441f403b8cb644dc01a8fb1038644a432c803b214a0fec8de403b8cb600d47d8865922aa44dc32f90d3019e070c894932f1fe2105c80882011e923d2c01d91e302060ec426a853d2092455c01b884f11b208fc15d82f68077455425d86dd22a100d632d8201006a06b42b88106806b06b4100807d0cb644dc0dc9117019e197c8698063040e19648aa864b06d241c403480972252039412b90a5024e00ec8088ff1058600d404c824310b606cc3ff8147209103965bd8ad5073e08ec64f80b31fe1025e32c8096819f196410080cf07f60d92067c65b2281025e1fd890e80d70d340e781e12235018688781b7220d017e1d980cf0aca072c15c400da196451c161900a8007000c100800d008606cc03081ad0402000c006805e80c30694aa083f880bf11fc145400d808601ac23a8094800706b40dc810f00be01840068003036e025c1a181c9221d025e0e4906a800706e40d6800300be01840348005012e0d0c75e8ebb0156419204bc1b9035a000c02f806100d200147838f0501564422006c06100be001408781ad037206cc2a78479090600344b6809701ca41941a1910881cb081c031865703e2229c45588e301ca0d0c835825f11d1039681c905f0072051c3ff4061800a000c08781ad037206cc2a7902720a242ec072809108f2120c86290cb0c9a0184314878503e2229c45591bb11c62174ab7907b0dce28c49e690cc81cb000c02f81b9217606b4828834721a63b7476d8005021e02ac86281b70392432a055c39917e9017e00283990006043c0d681b9036608042a7805f1db6409c82890bb1dba051c05580250392432c0db8785218a48b4268907b0ace099445240ab88f2120c86290cb0c9a01840b4405f800a06b40dc854f00be417c05584790906419483580630cae07c412f9350815700140d6805f1d7606e482f8ebd0732043c01281c920d6097c0db8785194a41945fa879680bf081c0028003021e06cc21281ad037203040fc82010a9e017c0c78025034605240e481f7056a08ec51380ab017603e45de80e513c102ae64f8bbb003602ac7f641f7962602ec1cf8080834740e40d181c98d0e28e42168a008347410452b8785194a035c019418f80be081c002810f035a06e40d9854f08f2120c006896d012e052481c903f2082195c0f892592501052601c89ca818f1ffc42d824280d34da41a1834520e101661008364800b011400181ad0372030410083c500b20db4012801306ca540488584a9000901660d6828b0596112c51c4005a18e44e4217825f193d000e0d685a9004a000c8ae95bd035a16a414d8024800706cc0d685a9034600944b6809703920d0408781b90a9e) (q (ReplayFast.packedGroup 6 0x3b411a402984962f42002c06100521e043bd8785000a0fb41d787750006015c8a4914b1e724f2403684d1019101b63b2877500ae3ce41d7890903dd015e00f83ed014211f4343400580c2469401480610eea1e143bd878100da1d7c3b2800507260f3c001829b073e1a1c492805b131a19c2002c2b50f0a1e043ba877b00520184036875f0af6153c01b80050d0e45248e291210176015a002c75f0eea001431891c506d900168a48005053629dc1b140958eea044a002c75f12c60a6c31d800514a501b61d987c92296455c3438639083e277c1e781490219018603087f50fb6371c1bd8cb880c300a406a839306c60092014c7f500c200a406a87750fb627bc6e3837503f2364c04188b313023842014c06101aa0e4c3d1877506de1f6c3fa8e19040203040fc829d17aa020c2ee806d0702364c17f947708560ad414187911aa20d8c1fb809d0cea00a49dd801080db0184033c7f50fb632e2030c0610f021dec3c2836f07521dd403383cf00da1f24086914b0d0e107c0a4406d872607e43ba95bb299202548a486f301ee1dc41db8667233a0fec1b180110a8a01b450a94e6812b0e4c1b1826c80cf019c1d487a50eea452c79c91492b7653247b786f301ee0ebc3b891470736199c04a83a5070a004204ac6b90e5d019e1d487750d0e019c3e491570cb24752033c41f0eea56eca64865b03b61ae4379914f05361bac89f4061a6761e043c291a501fa43e496c90f280b7080402d401b87ba00e41d780e9006203241cb806700c2006c26987c880370f7407d8797040225c40d78cb7003603aa033c78f01f604043c780e9072e08041ee897109e200c406487a528c24d1499d87c924ee010409083a706ae46f43178293012e134c4b1884905ea14fc3208823251a009c0c0824f069e02a400b811701da3532030d20b0c8a169429e88b880830e7c07440399e763a1c0ee8f2280633ce479081dd1d09004606481b900c206cc0e383a1020e0c0c1b78031208244bc890819f0336010484e8131109e236484e8205224200e4064830301fa0aec03392bd05aa0b1c168809900221cfa033d12f021608fc8654041a24200e406488550082432c07e843120ea025410382bb05420b4403382c7013241ac0a38343018d04c618b89ab050e10c2018c0c9060604c401881372132081442e884f0d82236488d803901924a0486292bd058e03f416a82d10132004209bc0c90606511c37382f2806304c40e383a101920c0c0db864d01fa10c415d81ad20c6051c09b90970542215483a82c721860b44018825f0132216209bc785062e099444390c325822f8a098d03d036e40fa090c16302b504763ed87f50fce4e1c48e817882330a343fa869682271f9c19e411185ce0fdc123400f81fa003a085c0611466099412f9079036e41da06cc0fd07fe0132061c33511ea1bdc12c8ee0812b080404a40bf875e09ca05cc3b1083901d603a8d90810b36449478d7c80eb30dc08580c11afa035c94784011b5e360c1c7829324ca011a035c48700d500de01b8201023200b4040807503d6469407e90ea80eb08040408087234a010e07e81a7001e000424584e3017d00de060802d023200dc3f7804300ab07e4623404385360e8404080c1005a046401b87ef01ae041c2ee84f1234a3514209807f195900de1d080d7020e4a3c7028be91bae0f0c0fc8c650526459c44a8145199500b618981611c0900ae35c82190d7900063ba866d0402003c02182b5003a015401b80c10116030c027908302fe18ac016800100560212000c08100022abc40788112376238c05c404f907e013c9a58649267a0e3497283d3077205f41ef938f0a424e6c03a81ba817318ac016956f118e193c14380b901ba3f32061c00f0cda00dc0458055008646641d8811d251e10548418267196d0216856811102263ff412a8fcc80ab0074007866d0086030c33684712b8500de14d801d8086003c01b84d9003a1b847c7401d856a003c336807d237a420c133801c806f3e2c0c890ea8057193c02a80852add007615a800f0cda00ac00e9083006e489c1c480c38536022a00ec00f1f16010c3ba866d0666030c1c5801d2332439433c90ae818706ec3cb929507ca0a6c0d24037a05600ac021800f0eea19b43158037037643643cb8569027e4a5442e90af2376193cab940378c5600ac0078f8b008603041b7838b035e1e248cc905521f642bc120834b0dce2dec64f80d9193900ae0078f8b008607e406082010eea19b43cc90f9071a0e2c0da81af233240ac82a90af0056051c103867921ca20fc841831d006e324464a8c0715a62de442b86ed100a275a021c00f0cda025c14d80e8801f003c06186ed21e5003e875829b001e0e7c875400f837243ac00781310366010c09084370a6e10e48de8a1503660cec30486072106030c81589cf02ee43e40a8831d049d003e09881b300862384090859f001e0804001823882630ec400180c3060613641b58077035a06e40ec893f0efa1e5c3e481f08187080411381370262030c0ef41318a9e4adc0d68139026243aa09bc48321d604dc10b40c38902030c3434137840213c477b8ef90442120409b863b23ae030c1f686890473041c0d681388443080411082278006041a110c1df08f6024487281b921b2080427880c1044e028c7e984a70441089e0ef847b21ca) (ReplayFast.packedGroup 6 0x4dc18890e5027622841e08b0b194e2b0209dc201056a037417a8fdf234a19fa09bc3b1040204c406081f907260d8c09a84150fc60ad4040805b02ae03ac5858ac1163a3ac41b887011f320f04577413183f203041008137040204c43f78ace8263080415a80810b7204c43f782b108764a3c06b8b1b06220a4c4229167104a22540e9947102b22bb400b814b116a07cc56e8c4b15f104de3f78abe826704ec00841318402284a010c1bd004104a61d782ea822f0a6c32a4115803625f2034c23300d10196238806481cf0e4c073404f8786013a01ac65d0069024e2c5809282270ebc0ba408d8536023200ac5610029044624281c6821f0fd44f5410d87264b32085c3930ce1041e37a835881e70e5407940cf8c7e033a080c3af0a8500860af802081ef0e4c0cb40f19a661f6469840eb840203ac1fa83e7165903ae1008ac307d22b4206dc201051a070404040d1876a08049478bb70f56035c4b880d117520f2c27e86a10b6e1e6c149816b108a2124480880910f225543808bcb234a0f945ce802b003619b43c986ef0e7a07a2068c0db04020ed40688b9d09fa1eac1c680d7251e25c42ee8413076201ec5be80fd05ba01fc14d8a3481a3036c1c69277060e07ca04ec5df0f820264420884d0166505443285b92aca1e441448a5f077a056493d8d4f1b220bfc04e838701a1036e3d587e7005103663ac8667002101561b58010809f0efc552813516c901360008796804b1f8c3fa8af2800f00dc030820100aa36f4003810703f2311c0128e0707ea17740408cad09e200dc1c9829b00fe104c9ad8d4501c60fdc02780d90036036c40d8a29061a1964088865f0099036e00d80111d66007206cc02502a5015610080251c0e001c08381f9188e32b401b874b06a20a0c13c40258402001c08381f9188e177465684f1010200941ff8d45053601fc2094025840200dc0408cad07260304208815519fa037414684310cde16846c34007818200dc5e480251c0e007c06b857b1bfa380c6de82291b0e0f5c003842b0e3a102409e8054804b0a6c65680c1006e2f240128dbd01b204d40a1801b1b0e000c6fe816f05fa0dcc13a405b87620e4c3d1840d003e035c8d283270d0e000c201805b0192158c12d40d98fb6380a058c29b2b39015634d82011792351467e808104e20a341e6829110e245940588054818f0fbc8d28d46817b2d446f6409784020ec414d8363082a02f435f8fea808308048d282f5018203747e94039840213c45e18d3f1882258458c402b80361e6200ec01b23c604cc3cc4001800206e4100801b003a108c15882b509fa00da00ec0e9071646641c6808b107e006c1048423196d00060dc801b07521074045840f267a0f3c01b928f01d2466400e821f000243b200ec20109fa469411580fd02fd006e063801d003606e4074401b873e031c00e80d903720e2c1c680c9107e06bc00d8397007200c426a91a5011e1e3c1299211196e0f04210843105c9006e10080c107320324020802b234a036c1588099006e32dc03f80b32422025c7af82d7119a071449684ed0035036e187892480570ec404f86410056261206cc1b9003a031c06ac0fd012d0036006812b03da04a2061cc2d0fde308a03ec0fd00f9013e10084db00ee0fdc26c804d06cd0076100804f03720b1406a8077018e0e7c26c801d01ba3a9c22c86070cce2334a5d807d054a3a3c1509211021e32da00ec20101aa13641cf804f03720e341c582c509b601dc063801d00fa10c406c80c301b632dc01b80a9056202ec03f8f9a81b7080402780d509b6136403b80c7071606e41c6801d00fa01341d682c5073e10c406c80c3073a014c26883b107260f048ce85a50e020a8c28c92110046036c0194023995e32440118b7c81b71f8c64d8cd51d622e12061c219040206e465b8037056201fc7af80b3013302644c8401d84021364268839f0762136c03b8927003a030c1d5804d1ded030e1d785a5032e1e940618cb6803b08041cf8927107e136426d80770a6e14e400e82cf086201341e081810b4628ac196401d81fa036c00e8a4a81b7080407e817f21060074569902d063a440206ac3b10866031c0dc808b009e02e449340a983921f8c06d404f8766031c15a804f015206bc078404f84020d9449491990006035c1d98169082a013c1048cb681530ad41c680c71252035405491bd01d604cc2a081af07c503ae49491990006035c3c78cb71d92030c05540a9840224a415a80d509a2466400180d700a632dc01b82b1018601fc15783990ace1e3c0c48739004e191c05480bb02e1035622980030422050c2188203059e016a063c78b018e03540d7857081ab08043c682b501120fcc3c581b9018e03541588cb700fe0e2c08380eb0c7610e40fc82610af903ae100878d056a02241f9878b0372031c06a82b1196e01fc01b80271f3602ec05481b50a9103561d88a290f9249dc4b180fd0c760c12063c201056a1e3404483f3006e06e4013836507620e2c060878b0cba49ac341863d018e240c4cf8ea701aa1f343e492770302136408a883881ab08041d882b1196e01fc7c58f5d086203f426884d9030209ec14f40c7840249ac15a878d01120fcc01b81b9004e035c1ea82b1196e01fc16f80a983921a843f18e0e81331fbc0cc406780ce0782036c65f061901861c980e480af)))) (q (q (ReplayFast.packedGroup 6 0xf9c2dc80b302a220dc41e9167116200d420d84ad0afe079c0c1828f08724b1c34c403587ce0f9400d8219006a00ec0d58293033e01a404281b300da15243b68368810b0f9400d8219007601a421682b5037605ec0b781ab00360ebc3b6810706d2197c03b888103ea06c424e811b031d01a61f2801b01720ebc3cb802b00221d6c4e784d100ee11641b581f5080a0674028c107031d00ee1f2801b056a000c09480a100a6044a01ac1830352523c21281aa80670ad4042801d01e203d41c987a300c20f04108810d021601740d580cf0cb619740a4806901f20f9c0198183035a06a4a478063060a459c07e8e8f054600d444a80ff00a21f0c0658dab048a377a019c2110cba196c00d80e7049204e401d803519aa1d2c019406981ea084404282b5003a03c4067865f0cba196c1c987a300c20f04086810b00ba06ac00d80930426064c1b480bb00d21f8c6ec409381ea084404282b5003a033c32e81ad012603f418240cf8036033a049c085056a03c407a81a9035a00741c987a300c20f04108810d021601740d582e103861b543088e8f054603fc02886d30036024c067c0d90f2d024e00d865d0cbe00d403182630f8600cc6098b85181e326a02ec611056a055c00189db08a61d64736805d0192167c0498301038603f416c80ce81eb021415a8059006e026405485b90166054405d883d107622c445d84ad0b060164112852f0e020452078c059003604d41118037013202a41f385b90166054405d8837107a20948b388231162225c25784ad0afe160c0a981e703060f0c07880f5033e051465b40f181d601ec0dd815901a61eb40924085856a0a6c0308223006e02640a8883722ce02140788117053601841c683e7293e038c06f844f089a069665b80fd04a2003c51e40f186c616442c7829b05f601844498045033e0a4c0d54085856a0a6c030803702a220dc8b3822301520bec078804503560a4c0cf8cb7043a1fbc04240458536000c022925101621b3c33e832881e30ad414d8061044603c408bc1ab0006045c225814b140d03c614d8061056a00dc0a8883722ce0f9c054813101e224e465b419f8fc60d7202dc393079e0d8c02d400181ca0e3c05c8001051e53543cc40d181ca0e3c05c89730ad21e5a00fc0d1003d027604e801e811f0ec4047407580ea007a02bc057003d066e00f820103a90476100811c8087010c00f4119803e080408c4199849a007a01fc201007d004e1008012832f08b400f41958762096a0c8c9d7003d05760ae801e83130afc00f4181840208ea057c201015d0336066801e80ff01fc00f40b5816a007a056c201015905fe100829481df03bc00f417dab9a007a0bcc195003d011e1008046818b080406241778c1e007a0bac2010d2d05c6171801e82db109c00f416b8826007a0b4c20112e105961d8857282c3253400f415f8f22007a04fc3b1013d056e144801e82ab08047534153a996007a02ec3b100b90546ab2801e8297080495641238762048a0a3c2012a0105061008f6c827b0ec423b413b84d6007a09bc865003d04c6a8f801e825b505400f412b876251a2093c20124e5046e100922e81db03b400f40b38166007a084c4fd003d037610080dc81d7046c00f40a7876213ba052c2010211028e10082f4812b1a943484089824e3892040c01f1a9a020407683f1177d020600f881d1a9900f6436801e8043080401e80a2803f0804075801f03f22b0a00fc0c1040203ac00f87c105560ac409a8afb056a020455a8021062202245708d0d15ad022610080eb003e1f0415582b1026a2bec10c83c1194e2c8a010c20101d62ad400f87c105560ac409a8afb0726050c5918eed106e20f48b388b12a5a060c1b183b1040203ac00f87c105560ac40a18b23082a13c415a80810176276c1088ae101b60d2200fc201004203ac596820101d62ca415a8081011202948d28b2315e222cc57d80c103f2007c55a8ac306220fbc0b28ae103fe2c32044c20101d602545944021840203ac59680d701120b140104089914204aa010c20101d62ad415a808102da1a840108b23011208dc57d4089840203ac55a816d07a204ac0fc8ac3071a029c1d394d101120504a5d408984020e3409580a7074e534406b831101d64a3c58682b5010215348f7841911fe56ac3808799010e0222053c3252689008610080eb234a2bc40b68ab501ae0c44947802115f60ad41f28e9a804308040758b0d07d60f443cd82b5010207e4561820f014e17740b5953b108a211c13b8901110a0084ad5412b840203ac570812b156a080407582b501020fbc8d28af08257080406b82c481d7080409b8131026a04ac0fc80eb01f22c043f18b4d251e035c1bf8b1281d71f8c1008131026e1c84685830f01820ad41f280eb01ee00ac5608093076d03ae1d88201026204dc18782b5043204b40a183111a160ef41ce869b0e4203040fc841509e202041f2801b01ee00aca83851f085a024c31080eb015e2b443b981d72bc621148008e70826f080415580c104021fd40fc8acd026204ac5a488b3160e0ad40408abd1016469434d8af7141a0d842ad81ff0622005c58c412b82620e4c1b182010fea04dc09887e316be469457b852b056a02040fb80bb0d0e0f3c02d801109b601dc26c812a826f08040988393056a02041b180bb0a5607dc09a87e30182) (ReplayFast.packedGroup 6 0x86a00ccd4d00271fbc6bb400f805200dc059815d03323882000c001002600641f2801b056a003c0a1812913f23bdc35f88810d9e028a00cc01d056a030400c8006803b06ac0fc80c1056a0f9402c801b075e007401b8eb31a16541c07b830f0fc610b432d839d07461be42cd81230c421dcc0578b2518ce578c2ee809f01c605b200ec2b50182006606e819a8027000415a80c1002602d406e8fd3000210c2009c2b50182004c01b81f9026a1f8c00c80d7251e01040d5817902ee005c05640198182319c71f8da517d608746664013856a00641b1839501b60a6c03080370d7e169c00981ab03f2007404c820b14be20dc8b3890d0262007c36780232a5a50e40c1802101c60e2c1fb83d913ce1b144f294df021d008e15a8363072a036c14d80610096042404b401f805e354200ec04300330ad400e80c1000e037406d801519fe2f2c063801e802b02ec7ef401381ae0384009801f056a0074060801501ba036c1c987a300c2000c00c401f99fe0ab47084019805613440ab82b5000e030400d80bb1d3a3f5c2b18567031e06ec7e287931fc614640ac83470e02034c5db40158182036c06e80070d7e02a405d80951fc1004e15a829b030a112c17d8a3725f62724022814a801f006c15a8113025100060fc8033056a004c14d836307ca018417d83950b1e16442d380370002023400780870cf6082c04c81890152005492881ab0046069400f806b087e0062011c061036a06bc1c5878d00420424830901b0a5a41a2010c1ab031a187c3ea8dc68033146c03082b50f261c040118021030606ec0ac8019026d008628d85dd00c254b44228847104a068c4038eed00ea157c449874b1b89005614d806107ca021c0548363072a026433d808d056a00dc17d873d0f16069400f806b087e005402281830356177428d855f11822314412884d072204b200ac78b05360d8c2c682fb1ab606ac0dd8159002a226409b401f86c60e5414d82b5012211ec06f80211dd20b6c118818a802b056409b8837121a459c3c3873d0cfa021c14d8061002a04f407189212872389405b8d92802b1b1435d810f029a371a007c001056a0a6c030803706c60e5417d83e506da022c2428079009a06ac0dc8091035a113400a873d0f32082c04c81890152461c380800f0bba008c28d92c5020a0f64362810f122224540d1809c80030a6c03083e5056a4cf400f804d000206bc0d680d10f3225cc09f80151ed632da00fc29b00c20d8c33e84730772037c0058009009202941f2836305360ad406f8ee905b607f2009c033056a006c00f87970f2610b43808013003a4b4c08192c704321ca4079803700d2082c04c81890376008c0c1952d108a20940ad813b1b21004e0198012805f1f546a740239c4a022419840138026006c00f8797085a0ad4341865d0cb2018c011809b0dba009a011c2b5000e030400d8797085a1a0c32e806b14521e4c38083930f4604d410c810b029e017405d81ab1f36146c03f80228027006c00f8797056a004c10c8211029e197400381ad000602ec10981aa8027007c017801b0f2e10b415a80c10d06004c0c481470cba06b400181b1035500be00d8797085a232ca5d401f803e0ad401a8003005e0dac3018010806b0ad4017801b0c0e10b40018173002100be00d801d139e4b4a00fc01b056a007c00e8219139e085401a849b03764a540178129017e1aa4018402fa52a0ad400d801d139e10e4130875b054e07d424e802f0eda00c4047402f803605ba00fc01f005e0322015cf5f05a63f7a00fc02b003e199c10880c1056a06242b082b5006e4a5402c803d00760ebc05480bb0732447201dc2b5006e006c07284d1007605fc05481cb01763c640c7403d9fd23a9475080aa805703043338211003e026410582b5031200dc94a843f0e7a016400d81ab08b217740aa81bb02b204dc41b88bf1fd23a942ab8ea109a20e6428c818e803f0ad43338211006e4a5421f80c10e7a016400d87a501ae4a3c8d2801503560ebc05c89cf09b213442a686211d3606ec2cc818f23de0f840ac8519020e1a6c015866d007a177400f812f03cd00f60618b6718a230e40cb8c2f037a04dc3cd83d105fa075c0b08837111623b416086ee803f035c0d5928f0c3e063400f803d1a6900ce0fc80c10066514c023804f003607443cb404f8536021c02640478066010c01988a1008e0054a2980d7056a006c00e81d100210056a2980d70f4a0ad400a80430036007422c836b00e2013c21686210a9a0eac53c849d0732063a027c08b00a60e6414240438536021c8d28042802b162c1b18014808f035c3d282b5075e0f9405c801b006a011c3cb802b0022015426892950376014c0284047856a0f9401a8e9b00b2006c01b80d703564a3c3e0842d0c4201a43c981012b4615343e3851923de1a6c023808501c6013c21f80a6808f0f9415a8e9b006e035c0d5928f0f8201b4422882502a21fbc0238017178902160c8822e809f0f9400d87930e7a0ad402c8037010a013c11785b9016605440eb883d118222c4258857f0aad02162ee806d108a211c412880702a2157c0c687ef178901b609882930fde02f2034c7170d52258ca5d403580364a3c06b80350206243ca7392c6806b006c94780d70f2e00ac4e7854125a6539c21c4033856a00cc10c83e5044600dc04c801b00b2)) (q (ReplayFast.packedGroup 5 0x7c5b985dd0031002e00b800f073e0a6c06084f1001607dc00a8001000e1c547cd401f801e0e7c06084f1001607e400b829b03ee005400080210bba007c8d2802505be004a010c00f073e00040cc8c62802b003c1cf80c1000201ec0fc801516e6318c0cc8c4e802b01ec2ee80150033003c06084f100022f44039816b04dd00562ee807b001e0e7c000801f002a0094701401580f6177400c800f073e0a6c00b80c1126200040108e0d03020052010c00f09e2008200fc00f073e13c4000816b1a9a06646b04019801e0e7c06084f1000205c4059802502d63582007c061001d004e00b800100dd003e004800102d2030401480fb056a469401b81f90242003c41b916702620062007c0b3002e00041aa8fb902763882005c001001d002600480010536112c1b18ee90006294a004c0010d0e000c060800b07320ad4004800b09b2136c0098053003e0374011800103ca13442b394bb01f5008e2298022803f002c00484d909b6004c0298453056a000400f803707261e8c2b1819502ea3f7c0158f5e803f002c00484d909b6004c029801f1fbe00ac7b086e11ec500ae0f68fec803f114c15a800102ea02cc00f802387261e8c2b18194803f00040144013802e07144c280cc80170ad402c8017000203941c98395006e000c0459261267e009c7f480b3039d002615a8017001203a449881108013030407082b500b2005c0008003019207dc0e2843701f600dc0908029001600248d280b3014a3eec0098056802f005c15a83e50002147434383ed03ca008c00f83dd298a04cc01f80d5236206bc8de91a51ed6019a011c51d09b2134ca6282af035a00c200fc3e5002e0fb4000851d0d0e0ad40f2801f0a9e0ebc2688455055e03140e58599041a03ec0b3816502ea04aa00fc01f09a20abc0e5925d024e109200fc51d075e0f74a6281330092017a00bc2b5002d00761e680ee802f000400b91a501f622cc1f2801f003a0304039401d8002005c1f291a501f622cc00f802500b20074010c0b302a2457c075401f9b1e380c0608bd1079203bc00ec07f00cd005e0d583e500b2000406081f9002e00b401481210166004c71086a10101004e0c880ed0025005e00083e500b207e400d80c1075e0394459880b0d36007400b8c2b18c630d45b98a0d02a2308441281ff112e091401c40178002007453e801b0182177400f8d611b4203b400b816d1baa07fc0ba401f8002007400d80c1003e05d405981ff1766005c5e1401f8bba000400e8a7d00360304020816d03fe03b401c80171a5d00760608c4f000e05c4040401b8182020c2ee801b17a235340af8006803701cc08f80ed0322) (q (ReplayFast.packedGroup 4 0xadc01b80090166004c00287f51a0d001e15a86be800b0424ac74003800e0ad4002800b001a00dc14d80131a9e03b40af85dd02fa05a40018d90801b0ad4002800e800f0ad4000800b000a00340048001000e061c05986870021004e3f38008802300240e681e31fda1f9c0a08d4f01da402a007c001001b469407d40058012108c00581cd037e018400385b9016600340dc800503023f62006c00102161a6c1ed8007001a3a3c46b8ef7001e1a1c064400f80021a1c01181fb06ce01f2006c009000210847af80051fb206bc0068fdf0d0e00aa006cfc71d423a8c02c87a308160194047827d1fce123c0d585510aa64cb2005c7f50011000e0008003089606840584009801206ac007829b0002002c03f8cb50002004400681f902c5003600a800f073e002400b829b000207dc0fc8083234a1a1c0068c2a80230054007839f0012005c14d84f10002078c009802500363584343800d07fa00da006c29b002201dc26c84db0019004e1f385dd00320f0c00a800f053616e40a88837107620948b388bb112e04c40f38183080e0dbc0dd8159003e005c0008013234a359a00fc51b06150066007839f0182002400b829b00022f445f78be7005201cc05d81f7234a07e43438ba516e6004489080ed09b2136c370900e8017030400081f90016) (ReplayFast.packedGroup 3 0x3f20004001812100060004004800b01820ad40cb800707260d8c020868702160c241548004800f000c0008082800b002400181870fea3fb40cb80010012047408c4003800200240608003056a00141c9836300b203940f187f50fb6061c5ea805b0d0e46940d58b9d0bba0c24076816b0146402c03d810b09b6052c34d832a800b0024000824b1335000e0018005056a001c00581cd01b60102003c00b00121f6c00081cd01b6016406e8e071a1217ac352801d107a01ec4588027095e19d401540058006108c0e68005056a0372002c29b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33454 : (runProg 6 (evenMask 217) (s33454,get4 s33454 0) p33454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h56 h64 h76 h80 h84 h96 h103 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R Z7110 u24 24),(R u1 Z3 1)⟩,⟨(R u80 (R u76 Z821 76) 80),Z4462,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1595 93),Z5190,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2498 49),(R Z5720 u96 96),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3572,(R Z7501 u24 24),(R Z162 u12 12)⟩,⟨(R u93 Z1082 93),Z4667,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z5312,Z1860,Z1860⟩,⟨(R (R Z2676 u84 84) u120 120),Z5986,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z343,Z3874,(R Z7675 u24 24),Z343⟩,⟨(R u93 Z1286 93),Z4831,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2049 56),(R Z5458 u96 96),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2946,(R Z6480 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z510,Z4186,Z510,Z510⟩,⟨Z1428,(R Z5083 u84 84),Z1428,Z1428⟩,⟨(R u45 Z2304 45),Z5593,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3065 64),(R (R Z6811 u44 44) u108 108),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3394,Z7210,(R u65 Z31 65)⟩,⟨Z908,(R Z4513 u96 96),Z908,Z908⟩,⟨Z1730,Z5219,Z1730,Z1730⟩,⟨(R u113 Z2519 113),(R Z5750 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R (R Z7548 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1133,Z4707,Z1133,Z1133⟩,⟨Z1924,(R Z5356 u84 84),Z1924,Z1924⟩,⟨(R u56 Z2748 56),(R (R Z6074 u44 44) u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z382,(R Z3986 u84 84),(R (R Z7748 u44 44) u108 108),Z382⟩,⟨Z1329,(R Z4850 u96 96),Z1329,Z1329⟩,⟨(R u109 Z2116 109),Z5502,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2984,(R (R Z6574 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z548 76),Z4242,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1486 93),Z5109,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z5622,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6849 u44 44) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R (R Z7272 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z960,(R Z4536 u96 96),Z960,Z960⟩,⟨Z1773,Z5255,Z1773,Z1773⟩,⟨(R u113 Z2554 113),Z5802,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z281,Z3718,Z7586,Z281⟩,⟨Z1164,Z4767,Z1164,Z1164⟩,⟨Z1967,(R Z5380 u84 84),Z1967,Z1967⟩,⟨Z2785,Z6352,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z399 80),Z4030,(R (R Z7801 u44 44) u108 108),(R u80 Z399 80)⟩,⟨Z1360,Z4874,Z1360,Z1360⟩,⟨Z2182,Z5530,Z2182,Z2182⟩,⟨Z3006,(R (R Z6638 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4310 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),Z5133,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),(R Z5658 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,Z6912,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,Z7354,(R u1 Z103 1)⟩,⟨Z999,Z4594,Z999,Z999⟩,⟨Z1822,Z5280,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z5852,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z299,Z3794,(R Z7640 u24 24),Z299⟩,⟨Z1193,(R Z4802 u96 96),Z1193,Z1193⟩,⟨(R u103 Z2019 103),(R Z5416 u84 84),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6428,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z477,Z4139,Z477,Z477⟩,⟨Z1406,Z4903,Z1406,Z1406⟩,⟨Z2229,Z5556,Z2229,Z2229⟩,⟨Z3038,Z6725,Z3038,Z3038⟩⟩,⟨⟨Z722,Z4394,Z722,Z722⟩,⟨Z1553,Z5156,Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z5693,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6996,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R (R Z7138 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4472 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,(R Z5196 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2507 113),(R Z5732 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3582,(R Z7508 u24 24),(R Z167 u12 12)⟩,⟨Z1114,Z4675,Z1114,Z1114⟩,⟨(R Z1868 u108 108),(R Z5328 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2680 u84 84) u120 120),Z6006,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z347,Z3878,(R (R Z7698 u44 44) u108 108),Z347⟩,⟨(R u93 Z1299 93),Z4836,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2060 103),(R Z5463 u96 96),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2962,Z6510,Z2962,Z2962⟩⟩,⟨⟨Z529,Z4206,Z529,Z529⟩,⟨Z1443,Z5089,Z1443,Z1443⟩,⟨(R u109 Z2313 109),(R Z5601 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3082,(R Z6821 u24 24),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3401,(R Z7227 u24 24),(R u1 Z36 1)⟩,⟨(R Z930 u84 84),(R Z4518 u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1749,Z5230,Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z5759,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z3647,(R Z7567 u24 24),Z247⟩,⟨Z1137,Z4730,Z1137,Z1137⟩,⟨Z1940,(R Z5362 u84 84),Z1940,Z1940⟩,⟨Z2759,Z6084,Z2759,Z2759⟩⟩,⟨⟨(R u80 Z387 80),Z3998,(R (R Z7752 u44 44) u108 108),(R u80 Z387 80)⟩,⟨Z1343,(R Z4856 u96 96),Z1343,Z1343⟩,⟨Z2133,Z5511,Z2133,Z2133⟩,⟨Z2988,Z6588,Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4258 u84 84),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1490 93),(R Z5116 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z5636,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6863 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,(R (R Z7276 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z981,(R Z4546 u96 96),Z981,Z981⟩,⟨(R Z1791 u39 39),(R Z5261 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2558 113),Z5808,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z286,Z3735,Z7606,Z286⟩,⟨(R Z1171 u24 24),Z4777,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1973,(R Z5387 u84 84),Z1973,Z1973⟩,⟨(R u56 Z2796 56),Z6378,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4039,(R (R Z7820 u44 44) u108 108),(R u1 Z420 1)⟩,⟨Z1374,Z4886,Z1374,Z1374⟩,⟨(R Z2186 u108 108),(R Z5536 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3016,(R (R Z6646 u44 44) u108 108),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4334,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5139 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),Z5663,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3258 u128 128),(R Z6947 u24 24),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,Z7374,(R u65 Z117 65)⟩,⟨Z1009,Z4603,Z1009,Z1009⟩,⟨Z1830,Z5293,Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z5861,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z305,Z3813,(R (R (R Z7653 u24 24) u44 44) u108 108),Z305⟩,⟨Z1198,Z4808,Z1198,Z1198⟩,⟨(R u103 Z2026 103),Z5425,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u56 Z2852 56),(R Z6450 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4147 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1410,Z5063,Z1410,Z1410⟩,⟨Z2235,Z5572,Z2235,Z2235⟩,⟨Z3044,(R (R Z6772 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R Z748 u16 16),Z4410,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),Z5163,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),Z5705,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3276 64),(R (R Z7009 u44 44) u108 108),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,(R (R Z7156 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z883,Z4486,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5206 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5737 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3595,Z7516,(R u76 Z182 76)⟩,⟨(R Z1119 u24 24),Z4698,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z1879 45),(R (R Z5341 u84 84) u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2708 113),Z6034,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z3882,(R (R Z7713 u44 44) u108 108),Z360⟩,⟨Z1310,Z4840,Z1310,Z1310⟩,⟨Z2067,Z5476,Z2067,Z2067⟩,⟨Z2969,Z6540,Z2969,Z2969⟩⟩,⟨⟨(R u76 Z539 76),Z4214,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1468 29),Z5096,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R Z5606 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3100 u128 128),(R (R Z6832 u44 44) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,(R Z7234 u24 24),(R u1 Z40 1)⟩,⟨Z934,(R Z4527 u96 96),Z934,Z934⟩,⟨Z1756,Z5237,Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z5780,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,Z3672,(R Z7572 u24 24),Z261⟩,⟨Z1143,Z4755,Z1143,Z1143⟩,⟨Z1948,(R (R Z5367 u84 84) u96 96),Z1948,Z1948⟩,⟨Z2777,(R (R Z6144 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z391,(R Z4008 u96 96),(R (R Z7777 u44 44) u108 108),Z391⟩,⟨Z1351,Z4861,Z1351,Z1351⟩,⟨(R Z2158 u44 44),Z5519,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2993,Z6612,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z599 76),(R Z4277 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1494 93),Z5122,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z5644,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3201,(R (R Z6867 u44 44) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z87,Z3489,(R (R Z7325 u44 44) u108 108),Z87⟩,⟨(R Z985 u84 84),(R Z4551 u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1799,(R Z5266 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z5815,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z291,Z3758,(R (R Z7615 u44 44) u108 108),Z291⟩,⟨Z1178,Z4783,Z1178,Z1178⟩,⟨(R u103 Z2004 103),(R Z5400 u84 84),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2830 103),(R Z6404 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4047,(R (R Z7825 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1383,Z4891,Z1383,Z1383⟩,⟨Z2204,(R Z5541 u96 96),Z2204,Z2204⟩,⟨Z3029,Z6664,Z3029,Z3029⟩⟩,⟨⟨(R Z693 u16 16),Z4362,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5145 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2381,Z5674,Z2381,Z2381⟩,⟨Z3263,(R Z6974 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3533,(R (R Z7381 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z4614,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,Z5300,Z1845,Z1845⟩,⟨(R u56 Z2641 56),Z5868,(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨Z329,Z3830,(R Z7663 u24 24),Z329⟩,⟨(R (R Z1248 u84 84) u96 96),(R Z4815 u96 96),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z2030,Z5438,Z2030,Z2030⟩,⟨Z2916,(R Z6460 u24 24),Z2916,Z2916⟩⟩,⟨⟨Z495,Z4155,Z495,Z495⟩,⟨Z1414,Z5068,Z1414,Z1414⟩,⟨(R Z2239 u108 108),Z5578,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3049,Z6796,Z3049,Z3049⟩⟩,⟨⟨Z776,(R Z4428 u96 96),Z776,Z776⟩,⟨(R u29 Z1567 29),Z5176,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),(R Z5710 u96 96),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3280 64),(R (R Z7020 u44 44) u108 108),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,Z7177,(R u65 Z27 65)⟩,⟨Z901,Z4496,Z901,Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5213,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5742 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3616,(R (R Z7532 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1125,Z4703,Z1125,Z1125⟩,⟨(R u109 Z1905 109),(R Z5350 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R Z6056 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3978,Z7721,(R (R Z378 u16 16) u24 24)⟩,⟨Z1322,Z4846,Z1322,Z1322⟩,⟨Z2083,Z5494,Z2083,Z2083⟩,⟨Z2976,(R (R Z6544 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z544 76),Z4226,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1477 29),Z5101,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z5615,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6840,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R (R Z7241 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z953,(R Z4532 u96 96),Z953,Z953⟩,⟨Z1761,(R Z5247 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z5787,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z267,Z3708,(R Z7576 u24 24),Z267⟩,⟨Z1147,Z4762,Z1147,Z1147⟩,⟨Z1956,(R (R Z5372 u84 84) u96 96),Z1956,Z1956⟩,⟨(R Z2781 u120 120),Z6260,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z395,Z4015,(R (R Z7797 u44 44) u108 108),Z395⟩,⟨Z1356,Z4867,Z1356,Z1356⟩,⟨Z2171,Z5523,Z2171,Z2171⟩,⟨Z2997,(R (R Z6630 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4294 u84 84),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1498 93),Z5128,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),Z5652,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3206 u128 128),(R Z6889 u24 24),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3498,(R Z7338 u24 24),(R u1 Z99 1)⟩,⟨Z992,Z4583,Z992,Z992⟩,⟨Z1815,Z5275,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z5845,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z295,Z3765,(R (R (R Z7636 u24 24) u44 44) u108 108),Z295⟩,⟨Z1182,(R Z4790 u84 84),Z1182,Z1182⟩,⟨(R u103 Z2009 103),(R Z5407 u84 84),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2835 u120 120),Z6420,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z459,Z4130,Z7833,Z459⟩,⟨Z1396,Z4896,Z1396,Z1396⟩,⟨(R Z2211 u44 44),Z5549,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3033,Z6704,Z3033,Z3033⟩⟩,⟨⟨(R u80 Z708 80),(R Z4378 u96 96),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1534 93),Z5151,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),Z5679,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3268 64),(R (R Z6985 u44 44) u108 108),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨Z139,Z3542,Z7492,Z139⟩,⟨(R u29 Z1057 29),Z4620,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1851,Z5305,Z1851,Z1851⟩,⟨Z2652,Z5976,Z2652,Z2652⟩⟩,⟨⟨(R u103 Z336 103),Z3861,(R (R (R Z7670 u24 24) u44 44) u108 108),(R u103 Z336 103)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z4824,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨(R u56 Z2044 56),Z5452,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2933 113),(R (R (R Z6468 u24 24) u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4178,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1420,(R Z5075 u84 84),Z1420,Z1420⟩,⟨(R u45 Z2298 45),Z5585,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3057 64),(R Z6806 u24 24),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4446,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1591 93),Z5182,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2476 80),(R Z5715 u96 96),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7066,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R (R (R Z7111 u24 24) u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R (R u80 Z827 80) u96 96),Z4466,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨(R Z1604 u96 96),Z5191,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2499 49),(R Z5722 u96 96),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3574,(R (R (R Z7505 u24 24) u44 44) u108 108),(R Z163 u12 12)⟩,⟨(R u93 Z1083 93),Z4670,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,(R (R Z5316 u84 84) u96 96),Z1863,Z1863⟩,⟨(R (R Z2677 u84 84) u120 120),Z6000,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u103 Z344 103),Z3875,(R Z7678 u24 24),(R u103 Z344 103)⟩,⟨(R u93 Z1287 93),Z4832,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2050 56),(R Z5459 u96 96),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2953,Z6504,Z2953,Z2953⟩⟩,⟨⟨Z512,Z4187,Z512,Z512⟩,⟨Z1431,(R Z5086 u84 84),Z1431,Z1431⟩,⟨(R u45 Z2306 45),Z5596,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3067,Z6812,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3395,(R Z7215 u24 24),(R u65 Z32 65)⟩,⟨Z926,(R Z4514 u96 96),Z926,Z926⟩,⟨Z1735,(R Z5224 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2521 113),(R Z5751 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,(R (R Z7549 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1134,Z4708,Z1134,Z1134⟩,⟨Z1934,(R Z5358 u84 84),Z1934,Z1934⟩,⟨(R u56 Z2749 56),(R (R Z6075 u44 44) u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u80 Z384 80),Z3990,(R (R Z7749 u44 44) u108 108),(R u80 Z384 80)⟩,⟨Z1330,(R Z4852 u96 96),Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z5508,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2985,(R (R Z6576 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨Z554,Z4246,Z554,Z554⟩,⟨(R u93 Z1487 93),Z5110,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z5623,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6856 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R (R Z7273 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z962,(R Z4542 u96 96),Z962,Z962⟩,⟨Z1774,Z5256,Z1774,Z1774⟩,⟨(R u113 Z2555 113),Z5804,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z282,Z3719,(R (R Z7590 u44 44) u108 108),Z282⟩,⟨Z1167,(R Z4773 u96 96),Z1167,Z1167⟩,⟨Z1969,(R Z5381 u84 84),Z1969,Z1969⟩,⟨(R Z2786 u120 120),(R Z6353 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z402,Z4031,Z7803,Z402⟩,⟨Z1368,Z4875,Z1368,Z1368⟩,⟨(R Z2183 u108 108),(R Z5532 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3009,(R (R Z6640 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4318,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1503 29),Z5135,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),(R Z5660 u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3216 64),(R Z6920 u24 24),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,(R (R Z7355 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1003,Z4595,Z1003,Z1003⟩,⟨Z1824,Z5282,Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z5854,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3799,(R Z7641 u24 24),Z300⟩,⟨Z1195,Z4803,Z1195,Z1195⟩,⟨(R u103 Z2022 103),(R Z5417 u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2846 56),Z6432,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z478,Z4142,Z478,Z478⟩,⟨Z1407,Z5058,Z1407,Z1407⟩,⟨Z2230,Z5557,Z2230,Z2230⟩,⟨Z3041,Z6727,Z3041,Z3041⟩⟩,⟨⟨Z724,Z4402,Z724,Z724⟩,⟨(R u29 Z1554 29),Z5159,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5699,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6999,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R (R Z7152 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4474,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5197 u84 84) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R Z5733 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3589,(R Z7509 u24 24),(R u76 Z172 76)⟩,⟨(R Z1116 u24 24),Z4676,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1869 u108 108),(R Z5330 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2682 49),Z6008,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,Z3879,(R (R Z7705 u44 44) u108 108),Z353⟩,⟨Z1304,Z4837,Z1304,Z1304⟩,⟨(R u103 Z2061 103),Z5464,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2964,Z6512,Z2964,Z2964⟩⟩,⟨⟨Z530,(R Z4210 u96 96),Z530,Z530⟩,⟨(R u76 Z1449 76),Z5090,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2314 109),(R Z5602 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3087,(R (R (R Z6822 u24 24) u44 44) u108 108),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,(R (R (R Z7231 u24 24) u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z931 u84 84),(R Z4519 u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1750,Z5232,Z1750,Z1750⟩,⟨(R u49 Z2526 49),Z5760,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z249,Z3649,(R Z7568 u24 24),Z249⟩,⟨Z1139,Z4731,Z1139,Z1139⟩,⟨Z1943,(R (R Z5363 u84 84) u96 96),Z1943,Z1943⟩,⟨Z2768,Z6092,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z388 80),Z4002,(R (R Z7769 u44 44) u108 108),(R u80 Z388 80)⟩,⟨Z1347,(R Z4857 u96 96),Z1347,Z1347⟩,⟨Z2136,Z5515,Z2136,Z2136⟩,⟨Z2989,(R (R Z6602 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z593 76),(R Z4262 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1491 93),Z5117,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z5637,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,(R (R Z6864 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,Z7278,(R u65 Z69 65)⟩,⟨Z982,(R Z4547 u96 96),Z982,Z982⟩,⟨(R u103 Z1796 103),(R Z5262 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,Z5809,Z2575,Z2575⟩⟩,⟨⟨Z288,Z3738,(R (R Z7612 u44 44) u108 108),Z288⟩,⟨(R Z1172 u24 24),Z4779,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1974,(R Z5388 u84 84),Z1974,Z1974⟩,⟨(R u103 Z2827 103),Z6380,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z429,Z4042,(R (R Z7821 u44 44) u108 108),Z429⟩,⟨Z1380,Z4887,Z1380,Z1380⟩,⟨Z2187,(R Z5537 u96 96),Z2187,Z2187⟩,⟨Z3018,(R (R Z6648 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4350,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5141 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z5667,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3259 u128 128),Z6954,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R (R Z7377 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R Z1012 u24 24),Z4604,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1831,Z5295,Z1831,Z1831⟩,⟨(R u113 Z2617 113),Z5862,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z306,Z3823,(R (R (R Z7660 u24 24) u44 44) u108 108),Z306⟩,⟨Z1199,Z4810,Z1199,Z1199⟩,⟨(R u103 Z2027 103),Z5426,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6451 u24 24),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4148 u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1411,Z5064,Z1411,Z1411⟩,⟨(R Z2236 u108 108),Z5574,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3045,Z6793,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z755 80),Z4415,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1564 29),Z5164,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z5706,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3277 64),Z7011,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z7158,(R u65 Z24 65)⟩,⟨Z894,Z4490,Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5207 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R Z5738 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3613,Z7517,(R u76 Z185 76)⟩,⟨(R Z1121 u24 24),Z4699,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z1880 45),(R Z5342 u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2713 113),Z6036,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,Z3885,(R (R Z7714 u44 44) u108 108),Z366⟩,⟨Z1315,Z4842,Z1315,Z1315⟩,⟨Z2069,Z5478,Z2069,Z2069⟩,⟨Z2972,(R (R Z6541 u44 44) u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z541 76),Z4216,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1469 29),Z5097,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R Z5607 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6833,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,Z7238,(R u1 Z41 1)⟩,⟨Z936,(R Z4528 u96 96),Z936,Z936⟩,⟨Z1757,Z5242,Z1757,Z1757⟩,⟨(R u49 Z2531 49),Z5781,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z262,Z3675,(R Z7573 u24 24),Z262⟩,⟨Z1144,Z4756,Z1144,Z1144⟩,⟨Z1950,(R (R Z5368 u84 84) u96 96),Z1950,Z1950⟩,⟨Z2778,(R Z6187 u24 24),Z2778,Z2778⟩⟩,⟨⟨Z392,Z4010,(R (R Z7778 u44 44) u108 108),Z392⟩,⟨Z1353,Z4863,Z1353,Z1353⟩,⟨(R Z2159 u44 44),Z5520,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2994,Z6616,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4278 u84 84),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1495 93),Z5124,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z5645,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3202,Z6869,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R Z7332 u24 24),(R u1 Z89 1)⟩,⟨(R Z986 u84 84),(R Z4552 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1808 103),(R Z5267 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),Z5816,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z292,Z3759,(R (R Z7616 u44 44) u108 108),Z292⟩,⟨Z1179,(R Z4786 u84 84),Z1179,Z1179⟩,⟨(R u103 Z2006 103),(R Z5401 u84 84),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2831,Z6406,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),Z4122,(R (R Z7827 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1386,Z4892,Z1386,Z1386⟩,⟨Z2207,Z5544,Z2207,Z2207⟩,⟨Z3030,Z6668,Z3030,Z3030⟩⟩,⟨⟨(R Z694 u16 16),Z4363,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5146 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z5675,Z2382,Z2382⟩,⟨(R u64 Z3265 64),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R Z7489 u24 24),(R u65 Z128 65)⟩,⟨(R u29 Z1050 29),Z4615,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1847,Z5301,Z1847,Z1847⟩,⟨(R u56 Z2645 56),Z5872,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u103 Z330 103),Z3833,(R (R (R Z7667 u24 24) u44 44) u108 108),(R u103 Z330 103)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z4820,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨Z2041,(R Z5443 u96 96),Z2041,Z2041⟩,⟨(R u113 Z2921 113),(R Z6463 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4170,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1415,Z5070,Z1415,Z1415⟩,⟨(R Z2240 u108 108),Z5579,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3051,(R (R Z6799 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4434,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1568 29),Z5178,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,(R Z5711 u96 96),Z2435,Z2435⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7022,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3385,Z7180,(R u65 Z28 65)⟩,⟨Z905,Z4506,Z905,Z905⟩,⟨Z1712,Z5215,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R Z5744 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3617,(R (R Z7539 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z1127,Z4704,Z1127,Z1127⟩,⟨(R u109 Z1906 109),(R Z5351 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6060,Z2734,Z2734⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3979,(R (R Z7734 u44 44) u108 108),(R (R Z379 u16 16) u24 24)⟩,⟨Z1323,Z4847,Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z5496,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,Z6548,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z545 76),Z4234,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1483 29),Z5103,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),Z5616,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6841 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,Z7246,(R u1 Z45 1)⟩,⟨Z954,(R Z4533 u96 96),Z954,Z954⟩,⟨Z1762,Z5248,Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z5788,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z270,Z3710,(R (R Z7581 u44 44) u108 108),Z270⟩,⟨Z1148,Z4763,Z1148,Z1148⟩,⟨Z1962,(R Z5373 u84 84),Z1962,Z1962⟩,⟨(R Z2782 u120 120),(R (R Z6266 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 Z396 80),Z4022,(R (R Z7798 u44 44) u108 108),(R u80 Z396 80)⟩,⟨Z1357,Z4870,Z1357,Z1357⟩,⟨Z2172,Z5526,Z2172,Z2172⟩,⟨Z2998,(R (R Z6632 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4296 u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1499 93),Z5129,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),(R Z5653 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3207 u128 128),(R (R Z6894 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,(R Z7340 u24 24),(R u1 Z100 1)⟩,⟨Z993,Z4584,Z993,Z993⟩,⟨Z1818,Z5276,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z5846,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z296,Z3767,(R Z7637 u24 24),Z296⟩,⟨Z1184,(R Z4794 u84 84),Z1184,Z1184⟩,⟨(R u103 Z2010 103),(R Z5409 u84 84),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 Z2841 56),(R (R Z6422 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z465,Z4131,Z7834,Z465⟩,⟨Z1401,Z4897,Z1401,Z1401⟩,⟨(R Z2212 u44 44),Z5550,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3034,(R Z6719 u24 24),Z3034,Z3034⟩⟩,⟨⟨(R u80 Z711 80),(R Z4379 u96 96),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1535 93),Z5152,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z5688,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 (R u56 Z3269 56) 64),Z6987,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3564,(R (R Z7494 u44 44) u108 108),Z141⟩,⟨(R u93 Z1070 93),Z4654,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z5306,Z1854,Z1854⟩,⟨Z2662,Z5978,Z2662,Z2662⟩⟩,⟨⟨Z340,Z3866,(R (R (R Z7671 u24 24) u44 44) u108 108),Z340⟩,⟨Z1254,(R Z4827 u96 96),Z1254,Z1254⟩,⟨Z2045,(R Z5454 u96 96),Z2045,Z2045⟩,⟨(R u113 Z2934 113),(R Z6471 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4179,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1422,(R Z5076 u84 84),Z1422,Z1422⟩,⟨(R u45 Z2299 45),Z5586,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3059 64),Z6807,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4450,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1592 93),Z5184,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5716 u96 96),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3317,(R Z7083 u24 24),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3325,(R Z7112 u24 24),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4470 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1619 64),Z5192,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u49 Z2505 49),(R Z5723 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3575,(R Z7506 u24 24),(R Z165 u12 12)⟩,⟨Z1091,Z4673,Z1091,Z1091⟩,⟨(R Z1865 u108 108),(R Z5318 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2678 u84 84),(R (R Z6002 u44 44) u108 108),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u103 Z345 103),Z3876,Z7689,(R u103 Z345 103)⟩,⟨(R u93 Z1292 93),Z4833,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2057 103),(R Z5461 u96 96),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2958,(R (R Z6506 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨Z524,(R Z4190 u84 84),Z524,Z524⟩,⟨(R Z1437 u12 12),(R Z5087 u84 84),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2307 45),(R Z5598 u96 96),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 Z3070 64),Z6813,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3397,Z7217,(R u65 Z34 65)⟩,⟨Z927,(R Z4515 u96 96),Z927,Z927⟩,⟨Z1736,Z5225,Z1736,Z1736⟩,⟨Z2522,(R Z5752 u96 96),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3642,(R (R Z7550 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1135,Z4722,Z1135,Z1135⟩,⟨Z1936,(R Z5360 u84 84),Z1936,Z1936⟩,⟨(R u56 Z2750 56),(R (R Z6076 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z385,Z3991,(R (R Z7750 u44 44) u108 108),Z385⟩,⟨Z1337,(R Z4853 u96 96),Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z5509,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2986,Z6580,Z2986,Z2986⟩⟩,⟨⟨Z557,Z4247,Z557,Z557⟩,⟨(R u93 Z1488 93),Z5112,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z5624,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6857,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R (R Z7274 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z979,(R Z4543 u96 96),Z979,Z979⟩,⟨(R Z1788 u39 39),(R Z5258 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2556 113),Z5805,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z283,Z3724,(R (R Z7598 u44 44) u108 108),Z283⟩,⟨(R Z1169 u24 24),Z4774,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1971,(R Z5383 u84 84),Z1971,Z1971⟩,⟨Z2787,Z6358,Z2787,Z2787⟩⟩,⟨⟨Z406,Z4032,(R (R Z7818 u44 44) u108 108),Z406⟩,⟨Z1369,Z4883,Z1369,Z1369⟩,⟨(R Z2184 u108 108),(R Z5533 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3011,(R (R Z6642 u44 44) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4326 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),Z5136,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),(R Z5661 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3237,Z6922,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,(R (R Z7363 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1004,Z4599,Z1004,Z1004⟩,⟨Z1825,Z5283,Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z5855,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z302,Z3800,(R (R (R Z7645 u24 24) u44 44) u108 108),Z302⟩,⟨Z1196,Z4804,Z1196,Z1196⟩,⟨(R u103 Z2024 103),Z5419,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6440,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z479,Z4143,Z479,Z479⟩,⟨Z1408,Z5060,Z1408,Z1408⟩,⟨Z2231,Z5567,Z2231,Z2231⟩,⟨Z3042,(R Z6736 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R Z745 u16 16),Z4403,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),Z5160,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),Z5700,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3274 64),Z7001,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R (R Z7153 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4478,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5201 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R Z5735 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3591,(R Z7510 u24 24),(R u76 Z176 76)⟩,⟨(R Z1117 u24 24),Z4686,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1870 u108 108),(R Z5335 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2693 49),Z6012,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z354,Z3880,Z7709,Z354⟩,⟨Z1307,(R Z4838 u96 96),Z1307,Z1307⟩,⟨(R u103 Z2063 103),Z5468,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2965,Z6516,Z2965,Z2965⟩⟩,⟨⟨Z531,(R Z4211 u96 96),Z531,Z531⟩,⟨(R u76 Z1455 76),(R Z5091 u96 96),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2315 109),(R Z5603 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3093,(R Z6823 u24 24),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,(R Z7232 u24 24),(R u1 Z38 1)⟩,⟨(R Z932 u84 84),(R Z4520 u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,Z5233,Z1751,Z1751⟩,⟨(R u49 Z2528 49),Z5777,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z255,Z3651,(R Z7570 u24 24),Z255⟩,⟨Z1140,Z4732,Z1140,Z1140⟩,⟨Z1946,(R (R Z5364 u84 84) u96 96),Z1946,Z1946⟩,⟨Z2769,Z6136,Z2769,Z2769⟩⟩,⟨⟨Z389,(R Z4006 u96 96),Z7771,Z389⟩,⟨Z1348,(R Z4858 u96 96),Z1348,Z1348⟩,⟨Z2156,Z5516,Z2156,Z2156⟩,⟨Z2990,(R (R Z6604 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4266 u84 84),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1492 93),Z5118,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z5638,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3169 64),(R (R Z6865 u44 44) u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R Z7308 u24 24),(R u65 Z70 65)⟩,⟨(R Z983 u84 84),(R Z4548 u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1797 103),(R Z5263 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2578 49),Z5810,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z289,Z3741,(R (R Z7613 u44 44) u108 108),Z289⟩,⟨(R Z1173 u24 24),Z4781,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1975,(R Z5389 u84 84),Z1975,Z1975⟩,⟨Z2828,(R Z6402 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z440 65),Z4043,(R (R Z7823 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1381,Z4888,Z1381,Z1381⟩,⟨(R Z2188 u108 108),(R Z5539 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3026,Z6656,Z3026,Z3026⟩⟩,⟨⟨Z671,Z4351,Z671,Z671⟩,⟨(R u29 Z1508 29),(R Z5142 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z5670,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3260 u128 128),(R Z6959 u24 24),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3530,(R (R Z7378 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R Z1014 u24 24),Z4610,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1834,Z5296,Z1834,Z1834⟩,⟨Z2628,Z5866,Z2628,Z2628⟩⟩,⟨⟨Z308,Z3827,(R Z7661 u24 24),Z308⟩,⟨Z1200,Z4811,Z1200,Z1200⟩,⟨(R u103 Z2028 103),(R Z5432 u96 96),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6452 u24 24),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u76 Z488 76),Z4152,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1412,Z5066,Z1412,Z1412⟩,⟨(R Z2237 u108 108),Z5575,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3046,(R Z6794 u24 24),Z3046,Z3046⟩⟩,⟨⟨(R u80 Z758 80),Z4422,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1565 29),Z5173,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5707,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R (R Z7016 u44 44) u108 108),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3363,Z7159,(R u65 Z25 65)⟩,⟨Z895,Z4494,Z895,Z895⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5211 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R Z5740 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3614,Z7519,(R Z190 u84 84)⟩,⟨Z1122,Z4700,Z1122,Z1122⟩,⟨(R Z1894 u39 39),(R Z5343 u84 84),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2719 113),Z6046,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3886,(R (R Z7715 u44 44) u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨Z1316,Z4843,Z1316,Z1316⟩,⟨Z2071,Z5480,Z2071,Z2071⟩,⟨Z2973,(R (R Z6542 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z542 76),Z4218,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1470 29),Z5099,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z5608,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3102 u108 108),Z6834,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3428,Z7239,(R u1 Z42 1)⟩,⟨Z941,(R Z4530 u96 96),Z941,Z941⟩,⟨Z1759,Z5244,Z1759,Z1759⟩,⟨(R u49 Z2532 49),Z5782,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z263,Z3679,(R Z7574 u24 24),Z263⟩,⟨Z1145,(R Z4757 u96 96),Z1145,Z1145⟩,⟨Z1951,(R (R Z5370 u84 84) u96 96),Z1951,Z1951⟩,⟨Z2779,(R (R Z6206 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u80 Z393 80),Z4012,(R (R Z7779 u44 44) u108 108),(R u80 Z393 80)⟩,⟨Z1354,Z4865,Z1354,Z1354⟩,⟨Z2161,(R Z5521 u96 96),Z2161,Z2161⟩,⟨Z2995,Z6620,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4280 u84 84),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1496 93),Z5125,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z5646,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3204,Z6870,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R (R (R Z7336 u24 24) u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z988,Z4556,Z988,Z988⟩,⟨(R u103 Z1809 103),Z5270,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2590 49),Z5838,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z293,Z3761,Z7618,Z293⟩,⟨Z1180,(R Z4787 u84 84),Z1180,Z1180⟩,⟨(R u103 Z2007 103),(R Z5402 u84 84),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2832 103),Z6412,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4123,(R (R Z7828 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1390,Z4893,Z1390,Z1390⟩,⟨Z2209,Z5546,Z2209,Z2209⟩,⟨Z3031,Z6680,Z3031,Z3031⟩⟩,⟨⟨(R Z695 u16 16),Z4370,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5147 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),Z5677,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z6976 u24 24),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3538,Z7490,(R u65 Z129 65)⟩,⟨(R u29 Z1051 29),Z4618,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1848,Z5302,Z1848,Z1848⟩,⟨(R u56 Z2646 56),Z5956,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u103 Z333 103),Z3847,(R (R (R Z7668 u24 24) u44 44) u108 108),(R u103 Z333 103)⟩,⟨(R (R Z1251 u96 96) u120 120),Z4821,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R u56 Z2042 56),Z5445,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2927 113),(R Z6464 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z497 76),Z4171,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1417,Z5071,Z1417,Z1417⟩,⟨Z2241,Z5580,Z2241,Z2241⟩,⟨Z3052,Z6800,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z805 80),Z4435,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1569 29),Z5180,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5712 u96 96),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z7023,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3392,(R Z7203 u24 24),(R u65 Z29 65)⟩,⟨Z906,Z4507,Z906,Z906⟩,⟨Z1723,Z5216,Z1723,Z1723⟩,⟨(R u113 Z2517 113),(R Z5745 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z218,Z3620,(R (R Z7546 u44 44) u108 108),Z218⟩,⟨Z1128,Z4705,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5352 u84 84) u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2736 56),Z6062,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z380,Z3982,(R (R Z7741 u44 44) u108 108),Z380⟩,⟨Z1327,Z4848,Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z5500,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2979,Z6552,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z546 76),Z4235,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1484 93),(R Z5104 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z5619,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6842,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R (R Z7250 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z957,(R Z4534 u96 96),Z957,Z957⟩,⟨Z1763,Z5251,Z1763,Z1763⟩,⟨(R u113 Z2552 113),Z5797,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,Z3715,Z7582,Z276⟩,⟨Z1160,Z4765,Z1160,Z1160⟩,⟨Z1963,(R Z5375 u84 84),Z1963,Z1963⟩,⟨(R Z2783 u120 120),(R (R Z6268 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z397 80),Z4023,(R (R Z7799 u44 44) u108 108),(R u80 Z397 80)⟩,⟨Z1358,Z4871,Z1358,Z1358⟩,⟨Z2179,Z5527,Z2179,Z2179⟩,⟨Z2999,(R (R Z6634 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4302 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5131,Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R Z5654 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3208 u128 128),(R Z6905 u24 24),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3501,(R Z7341 u24 24),(R u1 Z101 1)⟩,⟨Z997,Z4587,Z997,Z997⟩,⟨Z1819,Z5278,Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z5850,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z297,Z3773,(R Z7638 u24 24),Z297⟩,⟨Z1186,(R Z4797 u84 84),Z1186,Z1186⟩,⟨(R u103 Z2013 103),(R Z5410 u84 84),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (R Z6424 u44 44) u108 108),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z469,Z4135,Z469,Z469⟩,⟨Z1402,Z4901,Z1402,Z1402⟩,⟨(R Z2214 u44 44),Z5553,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3035,Z6723,Z3035,Z3035⟩⟩,⟨⟨(R u80 Z712 80),Z4384,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),Z5154,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2395 45),Z5690,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3270 64),Z6989,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z153,Z3566,Z7495,Z153⟩,⟨(R u93 Z1076 93),Z4655,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,Z5310,Z1856,Z1856⟩,⟨Z2668,Z5980,Z2668,Z2668⟩⟩,⟨⟨(R u103 Z341 103),Z3868,(R Z7673 u24 24),(R u103 Z341 103)⟩,⟨(R u29 Z1255 29),Z4828,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2046 56),(R Z5455 u96 96),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2939 113),(R Z6472 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z501 76),Z4182,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1424,(R (R Z5077 u84 84) u96 96),Z1424,Z1424⟩,⟨(R u45 Z2300 45),Z5588,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3061,Z6808,Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4451,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1593 93),Z5185,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),(R Z5718 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3318,(R Z7095 u24 24),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3333,(R (R Z7130 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4471 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5195 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2506 113),(R Z5724 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3581,(R Z7507 u24 24),(R Z166 u12 12)⟩,⟨Z1095,Z4674,Z1095,Z1095⟩,⟨(R Z1866 u108 108),(R Z5322 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2679 u84 84) u120 120),(R (R Z6004 u44 44) u108 108),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u103 Z346 103),Z3877,(R (R Z7690 u44 44) u108 108),(R u103 Z346 103)⟩,⟨(R u93 Z1293 93),Z4835,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2058 103),(R Z5462 u96 96),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2959,(R (R Z6508 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨Z525,Z4202,Z525,Z525⟩,⟨(R u76 Z1442 76),Z5088,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2312 45),(R Z5599 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3080,(R Z6818 u24 24),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z35,Z3399,(R (R Z7220 u44 44) u108 108),Z35⟩,⟨Z928,(R Z4516 u96 96),Z928,Z928⟩,⟨Z1737,Z5229,Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z5758,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3644,Z7552,Z244⟩,⟨Z1136,Z4726,Z1136,Z1136⟩,⟨Z1937,(R Z5361 u84 84),Z1937,Z1937⟩,⟨Z2754,Z6080,Z2754,Z2754⟩⟩,⟨⟨Z386,Z3995,(R (R Z7751 u44 44) u108 108),Z386⟩,⟨Z1342,(R Z4854 u96 96),Z1342,Z1342⟩,⟨(R u109 Z2128 109),(R Z5510 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2987,Z6584,Z2987,Z2987⟩⟩,⟨⟨Z564,(R Z4254 u84 84),Z564,Z564⟩,⟨(R u93 Z1489 93),Z5113,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z5633,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6858,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R (R Z7275 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z980,(R Z4544 u96 96),Z980,Z980⟩,⟨Z1789,(R Z5259 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z5806,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z285,Z3733,(R (R Z7605 u44 44) u108 108),Z285⟩,⟨(R Z1170 u24 24),Z4775,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1972,(R Z5385 u84 84),Z1972,Z1972⟩,⟨(R u56 Z2791 56),(R (R Z6374 u44 44) u108 108),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4038,(R (R Z7819 u44 44) u108 108),(R u1 Z408 1)⟩,⟨Z1370,Z4884,Z1370,Z1370⟩,⟨(R Z2185 u108 108),(R Z5535 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3012,(R (R Z6644 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4327 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5138 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),(R Z5662 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3255,(R (R Z6925 u44 44) u108 108),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R (R Z7370 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1005,Z4602,Z1005,Z1005⟩,⟨Z1828,Z5284,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z5856,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z303,Z3801,(R Z7647 u24 24),Z303⟩,⟨Z1197,Z4807,Z1197,Z1197⟩,⟨(R u103 Z2025 103),(R Z5420 u96 96),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z6449 u24 24),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4146 u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1409,(R Z5062 u96 96),Z1409,Z1409⟩,⟨Z2232,Z5569,Z2232,Z2232⟩,⟨Z3043,(R (R Z6741 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R Z747 u16 16),Z4404,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),Z5162,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5701,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u64 (R u56 Z3275 56) 64),(R (R Z7002 u44 44) u108 108),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R (R Z7154 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4479,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5203 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R Z5736 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3594,(R (R Z7515 u44 44) u108 108),(R u76 Z178 76)⟩,⟨(R Z1118 u24 24),Z4687,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1871,(R Z5338 u84 84),Z1871,Z1871⟩,⟨Z2705,Z6014,Z2705,Z2705⟩⟩,⟨⟨Z357,Z3881,(R (R Z7712 u44 44) u108 108),Z357⟩,⟨Z1309,Z4839,Z1309,Z1309⟩,⟨(R u103 Z2065 103),Z5475,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2968,Z6524,Z2968,Z2968⟩⟩,⟨⟨(R Z536 u12 12),(R Z4212 u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1461 u84 84) u96 96),Z5092,(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u109 Z2316 109),(R Z5605 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z6825 u24 24),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,(R Z7233 u24 24),(R u1 Z39 1)⟩,⟨(R Z933 u84 84),(R Z4526 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1755,(R Z5236 u96 96),Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z5778,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z256,Z3661,(R (R (R Z7571 u24 24) u44 44) u108 108),Z256⟩,⟨Z1142,(R Z4752 u84 84),Z1142,Z1142⟩,⟨Z1947,(R (R Z5366 u84 84) u96 96),Z1947,Z1947⟩,⟨Z2770,(R (R Z6142 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z390 80),(R Z4007 u96 96),(R (R Z7776 u44 44) u108 108),(R u80 Z390 80)⟩,⟨Z1349,Z4859,Z1349,Z1349⟩,⟨(R Z2157 u44 44),Z5518,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2991,Z6608,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4270 u84 84) u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1493 93),Z5121,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z5641,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,(R (R Z6866 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R Z7320 u24 24),(R u65 Z71 65)⟩,⟨(R Z984 u84 84),(R Z4550 u96 96),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1798 103),(R Z5265 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),Z5814,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z290,Z3756,(R (R Z7614 u44 44) u108 108),Z290⟩,⟨Z1174,Z4782,Z1174,Z1174⟩,⟨Z1976,(R Z5398 u84 84),Z1976,Z1976⟩,⟨(R u103 Z2829 103),(R Z6403 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4046,(R (R Z7824 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1382,Z4889,Z1382,Z1382⟩,⟨Z2189,(R Z5540 u96 96),Z2189,Z2189⟩,⟨Z3028,Z6660,Z3028,Z3028⟩⟩,⟨⟨(R Z692 u16 16),Z4352,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5143 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),Z5671,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3261 u128 128),(R Z6971 u24 24),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,(R (R Z7379 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1042,Z4611,Z1042,Z1042⟩,⟨Z1837,Z5297,Z1837,Z1837⟩,⟨(R u56 Z2635 56),Z5867,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R Z323 u39 39),Z3829,(R Z7662 u24 24),(R Z323 u39 39)⟩,⟨Z1230,Z4812,Z1230,Z1230⟩,⟨(R u103 Z2029 103),Z5434,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u56 (R Z2863 u24 24) 56),(R Z6456 u24 24),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R u76 Z489 76),Z4154,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1413,Z5067,Z1413,Z1413⟩,⟨(R Z2238 u108 108),Z5576,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3047,Z6795,Z3047,Z3047⟩⟩,⟨⟨(R u80 Z760 80),(R Z4426 u96 96),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1566 29),Z5175,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5708 u96 96),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u64 (R u56 Z3279 56) 64),(R (R Z7017 u44 44) u108 108),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,Z7163,(R u65 Z26 65)⟩,⟨Z900,Z4495,Z900,Z900⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5212,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R Z5741 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3615,(R (R Z7524 u44 44) u108 108),Z194⟩,⟨Z1124,Z4702,Z1124,Z1124⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5347 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2720 113),(R Z6055 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3954,(R (R Z7716 u44 44) u108 108),(R (R Z377 u16 16) u24 24)⟩,⟨Z1321,Z4844,Z1321,Z1321⟩,⟨(R Z2082 u120 120),Z5489,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2975,(R (R Z6543 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z543 76),Z4219,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1474 29),Z5100,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z5612,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6835,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,Z7240,(R u1 Z43 1)⟩,⟨Z942,(R Z4531 u96 96),Z942,Z942⟩,⟨Z1760,Z5245,Z1760,Z1760⟩,⟨(R u113 Z2549 113),Z5786,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z265,Z3707,(R Z7575 u24 24),Z265⟩,⟨Z1146,Z4758,Z1146,Z1146⟩,⟨Z1953,(R (R Z5371 u84 84) u96 96),Z1953,Z1953⟩,⟨Z2780,(R (R Z6208 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u80 Z394 80),Z4014,(R (R Z7780 u44 44) u108 108),(R u80 Z394 80)⟩,⟨Z1355,Z4866,Z1355,Z1355⟩,⟨Z2170,Z5522,Z2170,Z2170⟩,⟨Z2996,Z6624,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z605 76),(R Z4286 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1497 93),(R Z5127 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z5650,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3205 u128 128),Z6874,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R Z7337 u24 24),(R u1 Z92 1)⟩,⟨Z991,Z4572,Z991,Z991⟩,⟨(R u103 Z1810 103),Z5274,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2591 49),Z5844,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z294,Z3763,(R Z7635 u24 24),Z294⟩,⟨Z1181,(R (R Z4788 u84 84) u96 96),Z1181,Z1181⟩,⟨(R u103 Z2008 103),(R Z5403 u84 84),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2833 103),Z6416,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z455,(R Z4126 u84 84),(R (R Z7830 u44 44) u108 108),Z455⟩,⟨Z1395,Z4895,Z1395,Z1395⟩,⟨(R Z2210 u44 44),Z5548,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3032,Z6696,Z3032,Z3032⟩⟩,⟨⟨Z696,Z4374,Z696,Z696⟩,⟨(R u93 Z1533 93),Z5148,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),Z5678,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3267 64),Z6982,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,Z7491,(R u65 Z130 65)⟩,⟨(R u29 Z1056 29),Z4619,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1850,Z5304,Z1850,Z1850⟩,⟨(R u56 Z2647 56),Z5974,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z334,Z3854,(R (R (R Z7669 u24 24) u44 44) u108 108),Z334⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),Z4823,(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨Z2043,Z5449,Z2043,Z2043⟩,⟨(R u113 Z2928 113),(R (R (R Z6466 u24 24) u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4172,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1418,(R Z5073 u84 84),Z1418,Z1418⟩,⟨(R u45 Z2297 45),Z5584,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3053 64),Z6801,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4442,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1590 93),Z5181,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2470 80),(R Z5714 u96 96),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3283 64),Z7027,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3393,(R (R Z7208 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z907,Z4510,Z907,Z907⟩,⟨Z1729,Z5217,Z1729,Z1729⟩,⟨(R u113 Z2518 113),(R Z5746 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R (R Z7547 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1131,Z4706,Z1131,Z1131⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5354 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2737 56),Z6072,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u80 Z381 80),Z3983,Z7743,(R u80 Z381 80)⟩,⟨Z1328,(R Z4849 u96 96),Z1328,Z1328⟩,⟨(R u109 Z2115 109),Z5501,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2983,Z6556,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z547 76),Z4236,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1485 93),Z5105,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z5620,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6843,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R (R Z7258 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z959,(R Z4535 u96 96),Z959,Z959⟩,⟨Z1765,Z5253,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z5801,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z277,Z3716,Z7583,Z277⟩,⟨Z1161,Z4766,Z1161,Z1161⟩,⟨Z1966,(R Z5377 u84 84),Z1966,Z1966⟩,⟨(R Z2784 u120 120),Z6350,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z398,Z4026,(R (R Z7800 u44 44) u108 108),Z398⟩,⟨Z1359,Z4873,Z1359,Z1359⟩,⟨Z2180,Z5529,Z2180,Z2180⟩,⟨Z3000,(R (R Z6636 u44 44) u108 108),Z3000,Z3000⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4306 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z5132,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),(R Z5656 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,(R (R Z6910 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,(R (R Z7346 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z998,Z4588,Z998,Z998⟩,⟨Z1821,Z5279,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z5851,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z298,Z3793,(R Z7639 u24 24),Z298⟩,⟨Z1190,Z4800,Z1190,Z1190⟩,⟨(R u103 Z2015 103),(R Z5411 u84 84),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2843 56),Z6426,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z476,Z4138,Z476,Z476⟩,⟨Z1404,Z4902,Z1404,Z1404⟩,⟨Z2215,Z5554,Z2215,Z2215⟩,⟨Z3037,(R (R Z6724 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨Z714,Z4387,Z714,Z714⟩,⟨(R Z1552 u96 96),Z5155,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2398 45),Z5692,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3271 64),(R (R Z6994 u44 44) u108 108),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨Z160,Z3570,Z7496,Z160⟩,⟨(R u93 Z1077 93),Z4656,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,Z5311,Z1857,Z1857⟩,⟨(R Z2675 u120 120),(R Z5984 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u103 Z342 103),Z3873,(R Z7674 u24 24),(R u103 Z342 103)⟩,⟨(R u93 Z1281 93),Z4829,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2047 56),(R Z5457 u96 96),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2942,(R Z6476 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z504,Z4183,Z504,Z504⟩,⟨Z1426,(R Z5079 u84 84),Z1426,Z1426⟩,⟨(R u45 Z2303 45),Z5591,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3063 64),Z6810,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u80 Z818 80),Z4452,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1594 93),Z5186,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),(R Z5719 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3319,(R Z7107 u24 24),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33454 ok33454)
