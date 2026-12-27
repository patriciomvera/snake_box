import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s38011 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 1107994370387132486) (lf 57349)) (node (lf 64325255864341) (lf 136347495546947) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101239497) (lf 963864888861179934) (lf 15101239497) (lf 15101239497)) (node (lf 113038991888536552793096246) (lf 9150503894947532996662) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11476770955) (lf 85767142006812) (lf 140750642249736) (lf 11476770955)) (node (lf 8389107765) (lf 1116979578671136798) (lf 8389107765) (lf 8389107765)) (node (lf 17248821469) (lf 9372080983420424912926) (lf 17248821469) (lf 17248821469)) (node (lf 9335178535360133824700) (lf 16844488712) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 47832446984211) (lf 136350717116483) (lf 936857579513495608) (lf 47832446984211)) (node (lf 44535120453701) (lf 1144024266179592264) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 1135043456814514296) (lf 16577847527) (lf 16577847527)) (node (lf 3490077) (lf 1130534357884059662) (lf 3490077) (lf 3490077))) (node (node (lf 10847144912192639614982) (lf 878301994975412276) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100949364644900102929465358) (lf 1144008873822109724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983726) (lf 1008906383766847542) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3490125) (lf 137999849816102) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597575) (lf 13087637648) (lf 140754334384208) (lf 1597575)) (node (lf 31339772698647) (lf 1008923977362178134) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 6715425577628246376478) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 9371864833728054919240) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 112710479126669) (lf 95668115103774) (lf 7674584201973245181964) (lf 112710479126669)) (node (lf 12819292319) (lf 11678351504) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 123156980629600) (lf 1876163) (lf 1876163)) (node (lf 141304359002337) (lf 127553751547912) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1279055281468424212) (lf 112161730093132) (lf 9076734940747651481668) (lf 1279055281468424212)) (node (lf 128107132035271) (lf 1117009265485086804) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 1008905284121002036) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227943) (lf 129752774836244) (lf 3227943) (lf 3227943))) (node (node (lf 11342758052) (lf 1135014320561684532) (lf 11342758052) (lf 11342758052)) (node (lf 123159329734800) (lf 9150395794262824747036) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662515) (lf 116559910174798) (lf 16443662515) (lf 16443662515)) (node (lf 3473755) (lf 1130538757541249062) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074117765) (lf 13087408206) (lf 1108015261108060268) (lf 11074117765)) (node (lf 8120639543) (lf 1135043458626453624) (lf 8120639543) (lf 8120639543)) (node (lf 14832804045) (lf 9297978755151535980574) (lf 14832804045) (lf 14832804045)) (node (lf 1693419988130267192) (lf 1008923970718318670) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1216014781350232070) (lf 1008893184392585246) (lf 17180327958) (lf 1216014781350232070)) (node (lf 1613893) (lf 11678122062) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 954863187835650102) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 85221546557452) (lf 3326211) (lf 3326211))) (node (node (lf 1286289) (lf 138550008840259) (lf 9076861042636729712710) (lf 1286289)) (node (lf 42336231399437) (lf 6641539521041959993372) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1008918478260535372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277113) (lf 127553751547926) (lf 3277113) (lf 3277113))) (node (node (lf 130303739076749) (lf 1116992771199623222) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135043605) (lf 9298077833243826683932) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320629) (lf 7527091336166825705524) (lf 136905641320629) (lf 136905641320629)) (node (lf 3211625) (lf 138005219033144) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355835527) (lf 878288799225069596) (lf 140753998143606) (lf 13355835527)) (node (lf 1564851) (lf 963856091828633628) (lf 1564851) (lf 1564851)) (node (lf 6375989279) (lf 1116979577060179998) (lf 6375989279) (lf 6375989279)) (node (lf 1007723) (lf 9372063005305799114848) (lf 1007723) (lf 1007723))) (node (node (lf 114358941237388) (lf 98967322124340) (lf 1153030367264423972) (lf 114358941237388)) (node (lf 8412670172895966150788) (lf 1144013271063314484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 963882481718313036) (lf 16443547813) (lf 16443547813)) (node (lf 3162383) (lf 1098963530625744908) (lf 3162383) (lf 3162383))) (node (node (lf 99517413531813) (lf 117659421818947) (lf 1153052362060709992) (lf 99517413531813)) (node (lf 8117504253868195217548) (lf 954855490448949276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 1135043457082949752) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3227973) (lf 1130512369127571492) (lf 3227973) (lf 3227973))) (node (node (lf 1071961176664227982) (lf 1144024269602144328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 900812295054622750) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618382004) (lf 9150548929844295155764) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3449251) (lf 1107993270875504708) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548871) (lf 123158389325859) (lf 140754334302278) (lf 548871)) (node (lf 134702322573477) (lf 139646433083459) (lf 134702322573477) (lf 134702322573477)) (node (lf 1745097) (lf 1144008873956327454) (lf 1745097) (lf 1745097)) (node (lf 136905775538359) (lf 1135007169977630774) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1155085) (lf 1008892084880695324) (lf 140750776483848) (lf 1155085)) (node (lf 16980091061) (lf 11678318736) (lf 16980091061) (lf 16980091061)) (node (lf 2105569) (lf 109962706878536) (lf 2105569) (lf 2105569)) (node (lf 14093884496544365527102) (lf 91269867290632) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10256632915856606773254) (lf 139649252048963) (lf 140751447654456) (lf 10256632915856606773254)) (node (lf 44535120453641) (lf 1008918476381487180) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 100067236479030) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 90170355646484) (lf 3440927) (lf 3440927))) (node (node (lf 100616656707719) (lf 918841538447507508) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436465229) (lf 95667981238300) (lf 5436465229) (lf 5436465229)) (node (lf 7449944145) (lf 918844286823923784) (lf 7449944145) (lf 7449944145)) (node (lf 3375445) (lf 1130512369261789222) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7158066364012550996100) (lf 98965710725172) (lf 1130534363923857512) (lf 7158066364012550996100)) (node (lf 93696104730989123407855654) (lf 1135024766928781398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827019) (lf 7822230222052832739358) (lf 1827019) (lf 1827019)) (node (lf 9150697582724241866934) (lf 9150548940839411433544) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 112711552835717) (lf 878300893987373086) (lf 1153035863346249742) (lf 112711552835717)) (node (lf 17114325151) (lf 112161729937484) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 819754099502661684) (lf 1892547) (lf 1892547)) (node (lf 1157564759124410592) (lf 138004547862536) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1302559) (lf 116559775957027) (lf 9076861041537218084932) (lf 1302559)) (node (lf 15638012101) (lf 1117010364996714582) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425576) (lf 100067101491254) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162411) (lf 134150821412884) (lf 3162411) (lf 3162411))) (node (node (lf 15570641062) (lf 900827140072210486) (lf 15570641062) (lf 15570641062)) (node (lf 5839167571) (lf 819740899323330588) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 1008922876441264212) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375457) (lf 138001863180344) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1105927) (lf 117660831580246) (lf 140754334613612) (lf 1105927)) (node (lf 499763) (lf 1144052852273938499) (lf 499763) (lf 499763)) (node (lf 14832738461) (lf 8265042151815214858270) (lf 14832738461) (lf 14832738461)) (node (lf 141303956300009) (lf 1144037459110920270) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 96217938911371) (lf 1134996726899245086) (lf 140750776483862) (lf 96217938911371)) (node (lf 97926090784102505085681668) (lf 136351119966328) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 1135007172930797622) (lf 7315693605) (lf 7315693605)) (node (lf 3482023) (lf 747682759690207244) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 139651064365182) (lf 1153056757825585222) (lf 303139)) (node (lf 59928820162573) (lf 711654508266242076) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389501029) (lf 138550008840270) (lf 8389501029) (lf 8389501029)) (node (lf 3506491) (lf 138004682096662) (lf 3506491) (lf 3506491))) (node (node (lf 1062952877763674252) (lf 1144014369366499382) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544308434414017740820) (lf 1134992876326469660) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104933028069) (lf 9150404814656219037748) (lf 139104933028069) (lf 139104933028069)) (node (lf 3408241) (lf 891820488761327684) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1188989884648439812) (lf 94568940011548) (lf 114354578178056) (lf 1188989884648439812)) (node (lf 1466539) (lf 1144000076923781148) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 8265096195010743402526) (lf 14967038111) (lf 14967038111)) (node (lf 2056427) (lf 85221681618958) (lf 2056427) (lf 2056427))) (node (node (lf 14161436819) (lf 100066833752118) (lf 9002947946860493013028) (lf 14161436819)) (node (lf 56630687948871) (lf 954863186225037366) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 1144026466813460556) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 140754333827084) (lf 3178773) (lf 3178773))) (node (node (lf 125906229469349) (lf 123158389964896) (lf 9076897092324469669996) (lf 125906229469349)) (node (lf 8707854109071898083468) (lf 1144006674798854172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 98967724081204) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 1130517866685792292) (lf 3162439) (lf 3162439))) (node (node (lf 92487031301390908245950482) (lf 963882483530252364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577716439) (lf 963862689837924382) (lf 16577716439) (lf 16577716439)) (node (lf 2023543) (lf 9298276004821570879540) (lf 2023543) (lf 2023543)) (node (lf 3391869) (lf 140750642700356) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1106053) (lf 86871082819614) (lf 1130533262801600592) (lf 1106053)) (node (lf 134153036538034) (lf 1008922871206674499) (lf 134153036538034) (lf 134153036538034)) (node (lf 2040033) (lf 918829992099020830) (lf 2040033) (lf 2040033)) (node (lf 136905775440087) (lf 9150593966940080570422) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1207006482449645572) (lf 1116999920441557020) (lf 140751447654408) (lf 1207006482449645572)) (node (lf 1564735) (lf 112161461502028) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 136350985945208) (lf 827427) (lf 827427)) (node (lf 141304358887615) (lf 107762541953032) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 237595) (lf 13087654060) (lf 140753863868472) (lf 237595)) (node (lf 57729259970569) (lf 116557896908878) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032807) (lf 117659422523478) (lf 8121032807) (lf 8121032807)) (node (lf 3178789) (lf 16844783636) (lf 3178789) (lf 3178789))) (node (node (lf 127005875364007) (lf 963869282075697204) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750395977) (lf 1116988375569465372) (lf 53331750395977) (lf 53331750395977)) (node (lf 893033) (lf 1135017068938100808) (lf 893033) (lf 893033)) (node (lf 3539285) (lf 1130531060959739942) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 109960827043875) (lf 1130538761970434152) (lf 2483101701)) (node (lf 104465887019174) (lf 1117015860944044099) (lf 104465887019174) (lf 104465887019174)) (node (lf 2056403) (lf 9371756724247253647390) (lf 2056403) (lf 2056403)) (node (lf 66528440393833) (lf 9372062992111659581512) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7527046280383705464964) (lf 900827138461597726) (lf 140750642249748) (lf 7527046280383705464964)) (node (lf 565315) (lf 123156846215264) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 954862088324022324) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 134148673929224) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572064459407374) (lf 117660831809622) (lf 1153056757691367492) (lf 86441664369572064459407374)) (node (lf 5302214667) (lf 1135030261064368224) (lf 5302214667) (lf 5302214667)) (node (lf 1117020815994978472) (lf 1116992774689718326) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3195187) (lf 90170355646486) (lf 3195187) (lf 3195187))) (node (node (lf 11611234443) (lf 954870335600754742) (lf 11611234443) (lf 11611234443)) (node (lf 14295916691) (lf 9297978754052024352796) (lf 14295916691) (lf 14295916691)) (node (lf 68727597867093) (lf 1135024765519495254) (lf 68727597867093) (lf 68727597867093)) (node (lf 3490145) (lf 127553751547960) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764803079) (lf 136349106503715) (lf 1130538762373087342) (lf 4764803079)) (node (lf 516123) (lf 94568470151196) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 918821190637289502) (lf 6510338135) (lf 6510338135)) (node (lf 17249018101) (lf 9298167936022699835476) (lf 17249018101) (lf 17249018101))) (node (node (lf 783705509597364358) (lf 1144021518340046878) (lf 140753058463766) (lf 783705509597364358)) (node (lf 117111747322053) (lf 900818891184865332) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 954873083440300104) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 1130512367516958732) (lf 3178761) (lf 3178761))) (node (node (lf 1351843) (lf 100067236405302) (lf 1153049061915164752) (lf 1351843)) (node (lf 12249124497688531386380) (lf 9297870667660967264284) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104127639725) (lf 1144030865128407124) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408193) (lf 17181138966) (lf 3408193) (lf 3408193))) (node (node (lf 131403384971431) (lf 954873085252239432) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 9150593952646429409308) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 8265042163909842763828) (lf 136905641205941) (lf 136905641205941)) (node (lf 3195253) (lf 1044942876092203076) (lf 3195253) (lf 3195253)))) (node (node (node (lf 145140366778372) (lf 95667981148188) (lf 107756703383560) (lf 145140366778372)) (node (lf 2056363) (lf 810734804009386014) (lf 2056363) (lf 2056363)) (node (lf 193520556818512) (lf 8265105202209998159902) (lf 193520556818512) (lf 193520556818512)) (node (lf 1711436586065690684) (lf 129752774959212) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 29139004465157) (lf 112161460944963) (lf 7305793449980110340134) (lf 29139004465157)) (node (lf 98531217821732469624815622) (lf 1135007171320184886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 138549740404814) (lf 7449927719) (lf 7449927719)) (node (lf 3162391) (lf 747682759824424974) (lf 3162391) (lf 3162391))) (node (node (lf 125906229436549) (lf 138550143057955) (lf 125906229436549) (lf 125906229436549)) (node (lf 61028197556295) (lf 900814493943660572) (lf 61028197556295) (lf 61028197556295)) (node (lf 8523735119) (lf 1116991675312308276) (lf 8523735119) (lf 8523735119)) (node (lf 3293511) (lf 1071946881670430756) (lf 3293511) (lf 3293511))) (node (node (lf 12282388627) (lf 1008918479804039244) (lf 12282388627) (lf 12282388627)) (node (lf 14430150857) (lf 1144006674933071902) (lf 14430150857) (lf 14430150857)) (node (lf 69827109511223) (lf 900819986267308086) (lf 69827109511223) (lf 69827109511223)) (node (lf 3506557) (lf 1044943975603830854) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 13087604880) (lf 1130537660848177232) (lf 1597573)) (node (lf 1499191) (lf 1135023667417153620) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 1008901984646594590) (lf 778315) (lf 778315)) (node (lf 140204310421687) (lf 9372062982216054931510) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 112711552835723) (lf 1144021518205829148) (lf 140753461166088) (lf 112711552835723)) (node (lf 4228309023) (lf 123156577779808) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 109962841096264) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099733975230) (lf 108859906113544) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269907) (lf 107214598930486) (lf 9076689904751377694788) (lf 1269907)) (node (lf 114912455614661) (lf 138548129792078) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757368004680) (lf 139649655079038) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309861) (lf 114359611818004) (lf 3309861) (lf 3309861))) (node (node (lf 8486285992611741450374) (lf 1116991671687995444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724066449) (lf 7527082315773431414812) (lf 114912724066449) (lf 114912724066449)) (node (lf 1990771) (lf 1008918478394753100) (lf 1990771) (lf 1990771)) (node (lf 3539287) (lf 1130534359494672422) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630618117) (lf 112159850332227) (lf 1130534364192292972) (lf 4630618117)) (node (lf 135252682399910) (lf 1135030264486920288) (lf 135252682399910) (lf 135252682399910)) (node (lf 9224371956932425629850) (lf 7822239229252087496734) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988264583272) (lf 8265105227498765598796) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1171471) (lf 954870333990141982) (lf 140753863868436) (lf 1171471)) (node (lf 1614019) (lf 98967724621876) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1135006073419169844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 17181138952) (lf 3227907) (lf 3227907))) (node (node (lf 10671595665) (lf 123158389948512) (lf 9076734941847163109446) (lf 10671595665)) (node (lf 15772246155) (lf 1144052853481914492) (lf 15772246155) (lf 15772246155)) (node (lf 7449960491) (lf 109962706141256) (lf 7449960491) (lf 7449960491)) (node (lf 3359031) (lf 107762541953046) (lf 3359031) (lf 3359031))) (node (node (lf 95119232770189) (lf 1008906383028650038) (lf 95119232770189) (lf 95119232770189)) (node (lf 8929188018558074372242) (lf 918820091125661724) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389300) (lf 1135043457217167480) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3195235) (lf 138004682096696) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617434119) (lf 138551552508028) (lf 1130538762775740532) (lf 2617434119)) (node (lf 1548467) (lf 900805697045331996) (lf 1548467) (lf 1548467)) (node (lf 6376054863) (lf 9371864810638310735902) (lf 6376054863) (lf 6376054863)) (node (lf 2056315) (lf 9298167937122211463254) (lf 2056315) (lf 2056315))) (node (node (lf 9731956877) (lf 11678318627) (lf 7674593222366639472676) (lf 9731956877)) (node (lf 8412670172896167502018) (lf 963869285968166964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 1135017068535447624) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 1062934733606715404) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 109962841055304) (lf 1153052360450097232) (lf 1351717)) (node (lf 130306155323533) (lf 810740302372831260) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 1144031964640034902) (lf 130307497500845) (lf 130307497500845)) (node (lf 3522881) (lf 90170355810340) (lf 3522881) (lf 3522881))) (node (node (lf 855780147877691534) (lf 1117002671837872200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 52232641372183) (lf 94569275572254) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664330421) (lf 9150503893848021368884) (lf 139104664330421) (lf 139104664330421)) (node (lf 3309943) (lf 1071964473856475204) (lf 3309943) (lf 3309943)))) (node (node (node (lf 5033271307) (lf 819740898585133084) (lf 891820483057057800) (lf 5033271307)) (node (lf 499765) (lf 86871082909726) (lf 499765) (lf 499765)) (node (lf 23623114832) (lf 9298167906335885885470) (lf 23623114832) (lf 23623114832)) (node (lf 9445872513900345131228) (lf 17181139067) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10182981046450943836164) (lf 123156577386563) (lf 891820483057057848) (lf 10182981046450943836164)) (node (lf 1035937878814244998) (lf 954873081829687368) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 1008923975550238806) (lf 16040927463) (lf 16040927463)) (node (lf 3326231) (lf 936833944174329870) (lf 3326231) (lf 3326231))) (node (node (lf 8412526040113556504708) (lf 139649654702147) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 52232104501263) (lf 963864888726962204) (lf 52232104501263) (lf 52232104501263)) (node (lf 139654017663206) (lf 918834391219273782) (lf 139654017663206) (lf 139654017663206)) (node (lf 3162443) (lf 1130538757407031332) (lf 3162443) (lf 3162443))) (node (node (lf 1482805) (lf 117653516173379) (lf 1482805) (lf 1482805)) (node (lf 1843415) (lf 900814494077878302) (lf 1843415) (lf 1843415)) (node (lf 69826975260727) (lf 9298059833138968330294) (lf 69826975260727) (lf 69826975260727)) (node (lf 3408255) (lf 1071965573368102982) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90117) (lf 13087637539) (lf 1130538759688732742) (lf 90117)) (node (lf 64324987297813) (lf 136352529055822) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711950549) (lf 1008900885134966814) (lf 16711950549) (lf 16711950549)) (node (lf 113039213249465437307715638) (lf 954863182198456374) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 13624254603) (lf 107212853329948) (lf 936857579513495560) (lf 13624254603)) (node (lf 8389107741) (lf 1134993977180651550) (lf 8389107741) (lf 8389107741)) (node (lf 1843421) (lf 11678351528) (lf 1843421) (lf 1843421)) (node (lf 2089087) (lf 10402054152) (lf 2089087) (lf 2089087))) (node (node (lf 30238650327047) (lf 138549740724348) (lf 140750776483896) (lf 30238650327047)) (node (lf 57729259987013) (lf 112159850348620) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 1144050656069271672) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 1098963530759962638) (lf 3522845) (lf 3522845))) (node (node (lf 100617059377319) (lf 900818886352863267) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 810743600907714588) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976937) (lf 1116992774823936054) (lf 7449976937) (lf 7449976937)) (node (lf 3359055) (lf 882796796832153638) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1204363) (lf 11678122019) (lf 1062977065811017832) (lf 1204363)) (node (lf 65424767508519) (lf 1117010363385823299) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 7379508364282998194206) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363734) (lf 963880277192065096) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 112711552868493) (lf 107214061944862) (lf 1153049057351761932) (lf 112711552868493)) (node (lf 17114325175) (lf 98967590404148) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 136351120162936) (lf 1876131) (lf 1876131)) (node (lf 141304358969569) (lf 127551604064264) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1279055281468424204) (lf 112163273670732) (lf 1153035866970128452) (lf 1279055281468424204)) (node (lf 15638012103) (lf 1135023663994601556) (lf 15638012103) (lf 15638012103)) (node (lf 128108474212521) (lf 1116991675178090548) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260711) (lf 138004547862548) (lf 3260711) (lf 3260711))) (node (node (lf 127554691580068) (lf 1144013269854871604) (lf 127554691580068) (lf 127554691580068)) (node (lf 123159329702032) (lf 9297969746852769595420) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880275) (lf 123156980039758) (lf 16577880275) (lf 16577880275)) (node (lf 3490139) (lf 140748629696550) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 116561319952468) (lf 1108015258960576620) (lf 13221601413)) (node (lf 8120639541) (lf 1144050653250650179) (lf 8120639541) (lf 8120639541)) (node (lf 16980353237) (lf 9371765731446508404766) (lf 16980353237) (lf 16980353237)) (node (lf 141303956300021) (lf 1144031961552699470) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 96216999387275) (lf 1008913529518686238) (lf 936856480001851414) (lf 96216999387275)) (node (lf 46734412161093) (lf 116559910666324) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 963870387090407478) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 137998104690700) (lf 3350935) (lf 3350935))) (node (node (lf 1843357) (lf 138551552737404) (lf 9076870049835984470086) (lf 1843357)) (node (lf 59928551710733) (lf 6715326497336932417564) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 1117004869317623884) (lf 1941613) (lf 1941613)) (node (lf 3309881) (lf 138004279394326) (lf 3309881) (lf 3309881))) (node (node (lf 846771849111306380) (lf 1116999922186387510) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531287650685304900) (lf 9371864809538799108124) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 139104664576213) (lf 819754093462863924) (lf 139104664576213) (lf 139104664576213)) (node (lf 3309929) (lf 17181139000) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13356032135) (lf 92369916755996) (lf 140754334695542) (lf 13356032135)) (node (lf 1564843) (lf 1008892088102420508) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 1134993975838097438) (lf 8523603999) (lf 8523603999)) (node (lf 2072827) (lf 9372081019704308629600) (lf 2072827) (lf 2072827))) (node (node (lf 1543675923) (lf 98967321337908) (lf 8560226089090658467876) (lf 1543675923)) (node (lf 1630279) (lf 900819990696493110) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1008918477992099916) (lf 15369543845) (lf 15369543845)) (node (lf 3211535) (lf 1130537656284774412) (lf 3211535) (lf 3211535))) (node (node (lf 95119098552453) (lf 117660831826006) (lf 1153055660595642472) (lf 95119098552453)) (node (lf 8707800064226900869260) (lf 1008898685977493532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 1144050656337707128) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3260741) (lf 936838887815544859) (lf 3260741) (lf 3260741))) (node (node (lf 8781505959233624260750) (lf 112163272900684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134471) (lf 918826693564137502) (lf 14430134471) (lf 14430134471)) (node (lf 9150688575524852891828) (lf 9150593965840568942644) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3187075) (lf 1130538759554515012) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 136352529055779) (lf 1044949473161969744) (lf 286739)) (node (lf 134702859460773) (lf 139651063988302) (lf 134702859460773) (lf 134702859460773)) (node (lf 2040021) (lf 810743601041932318) (lf 2040021) (lf 2040021)) (node (lf 140204444672231) (lf 8265096208204882935862) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 42333143932939) (lf 1008892084880957468) (lf 1044949469739221000) (lf 42333143932939)) (node (lf 12684992669) (lf 98967321968692) (lf 12684992669) (lf 12684992669)) (node (lf 17248821457) (lf 112161730134092) (lf 17248821457) (lf 17248821457)) (node (lf 141304358953199) (lf 137999849668616) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10256777031044682629126) (lf 139651064332414) (lf 140753058463800) (lf 10256777031044682629126)) (node (lf 57729259986953) (lf 1117004867438575692) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 112161864384588) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 137999715434516) (lf 3473695) (lf 3473695))) (node (node (lf 127005875314855) (lf 107214463942708) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750412361) (lf 954858788983832604) (lf 53331750412361) (lf 53331750412361)) (node (lf 909417) (lf 109962840358984) (lf 909417) (lf 909417)) (node (lf 3391829) (lf 936839992360697894) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1089541) (lf 107214464483380) (lf 1099005862830047336) (lf 1089541)) (node (lf 93696104730989123407855638) (lf 1144031961552699459) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056415) (lf 8264952079822667284510) (lf 2056415) (lf 2056415)) (node (lf 9372063017957162926262) (lf 9150593976835685220424) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 112711552966797) (lf 819744752982736926) (lf 1153049057485979662) (lf 112711552966797)) (node (lf 499769) (lf 11543904334) (lf 499769) (lf 499769)) (node (lf 1892515) (lf 900818892795478068) (lf 1892515) (lf 1892515)) (node (lf 141304291885280) (lf 130852286480392) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 34636696838159) (lf 116561320181844) (lf 1153051260133146692) (lf 34636696838159)) (node (lf 15638077641) (lf 1135024763506229334) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 954863188104085558) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195179) (lf 138005084798996) (lf 3195179) (lf 3195179))) (node (node (lf 15570641060) (lf 100060793061411) (lf 15570641060) (lf 15570641060)) (node (lf 5704933395) (lf 7822239228152575868956) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 1117009267498352724) (lf 2007157) (lf 2007157)) (node (lf 3408225) (lf 108862053597240) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1006706695) (lf 123154966773795) (lf 1099009161364930670) (lf 1006706695)) (node (lf 499739) (lf 1144052856904466556) (lf 499739) (lf 499739)) (node (lf 16980353181) (lf 9150485867354883948574) (lf 16980353181) (lf 16980353181)) (node (lf 17249018103) (lf 1135043453861691470) (lf 17249018103) (lf 17249018103))) (node (node (lf 96217938911367) (lf 1134993975838007326) (lf 1044949469739221014) (lf 96217938911367)) (node (lf 97926681079912863791333380) (lf 138550143221884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1144014372185554998) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 85221546852364) (lf 3514795) (lf 3514795))) (node (node (lf 319523) (lf 98967723868195) (lf 8707908152260916215888) (lf 319523)) (node (lf 59928551661581) (lf 7822131141761518780444) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693645) (lf 1008922876307046484) (lf 7315693645) (lf 7315693645)) (node (lf 3522875) (lf 134150821412886) (lf 3522875) (lf 3522875))) (node (node (lf 8707709974640019669132) (lf 1144021519950659638) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916741) (lf 1144000075715428380) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028053) (lf 9297978767246163886132) (lf 139104933028053) (lf 139104933028053)) (node (lf 3457393) (lf 1130512371275055172) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1188989884648439812) (lf 94568469520412) (lf 127550328324104) (lf 1188989884648439812)) (node (lf 1466523) (lf 92369581113374) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 9150539910550412492830) (lf 17114587295) (lf 17114587295)) (node (lf 2072701) (lf 16844546070) (lf 2072701) (lf 2072701))) (node (node (lf 115460667555987) (lf 107214598897718) (lf 9076734923155465437220) (lf 115460667555987)) (node (lf 47834057990151) (lf 963870385479794742) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 117659019165774) (lf 7047274535) (lf 7047274535)) (node (lf 3195157) (lf 85221680775182) (lf 3195157) (lf 3195157))) (node (node (lf 125905424130181) (lf 136351119769635) (lf 1153056760375722092) (lf 125905424130181)) (node (lf 61028331806791) (lf 95669055619100) (lf 61028331806791) (lf 61028331806791)) (node (lf 8523735147) (lf 954862088726675508) (lf 8523735147) (lf 8523735147)) (node (lf 3211591) (lf 1044925283906158628) (lf 3211591) (lf 3211591))) (node (node (lf 12282405043) (lf 1008918473160097827) (lf 12282405043) (lf 12282405043)) (node (lf 16577650887) (lf 1008898686111711262) (lf 16577650887) (lf 16577650887)) (node (lf 69827109511283) (lf 9372062981116543303732) (lf 69827109511283) (lf 69827109511283)) (node (lf 3416479) (lf 140754334285892) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 107212988088350) (lf 1071971070926241872) (lf 1138821)) (node (lf 134152566751396) (lf 1008922877850550356) (lf 134152566751396) (lf 134152566751396)) (node (lf 2040009) (lf 95668115456030) (lf 2040009) (lf 2040009)) (node (lf 136905775440055) (lf 9298167919530025418806) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 95117487743115) (lf 1134992876326379548) (lf 1108013059601661960) (lf 95117487743115)) (node (lf 516151) (lf 11275468878) (lf 516151) (lf 516151)) (node (lf 843843) (lf 138550009200764) (lf 843843) (lf 843843)) (node (lf 140204310388959) (lf 107760394469384) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 253979) (lf 98967589650467) (lf 140753998102584) (lf 253979)) (node (lf 57729796874249) (lf 117657408553038) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274569) (lf 123156980662368) (lf 7047274569) (lf 7047274569)) (node (lf 3195173) (lf 107762541953044) (lf 3195173) (lf 3195173))) (node (node (lf 127005338427527) (lf 963877534721294388) (lf 127005338427527) (lf 127005338427527)) (node (lf 5436448841) (lf 1135002774078980124) (lf 5436448841) (lf 5436448841)) (node (lf 893009) (lf 1144024268192858184) (lf 893009) (lf 893009)) (node (lf 3359063) (lf 1062940781927301158) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 109960827043907) (lf 140753058881640) (lf 4630585349)) (node (lf 1107989974220161190) (lf 1117015865977405536) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728667) (lf 7379517371482252951582) (lf 1728667) (lf 1728667)) (node (lf 66528440393785) (lf 1008918473160114252) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 7527046286980976582794) (lf 86866653634590) (lf 140750776483860) (lf 7527046286980976582794)) (node (lf 581699) (lf 136350985748600) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 963869287578779700) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 138005084798984) (lf 3187075) (lf 3187075))) (node (node (lf 14966579343) (lf 123156845821987) (lf 8560226107782356140102) (lf 14966579343)) (node (lf 99740291179273090748661770) (lf 1144037460319125600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 1135007173199233078) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 91269867290646) (lf 3391797) (lf 3391797))) (node (node (lf 15772000427) (lf 963870381587324982) (lf 15772000427) (lf 15772000427)) (node (lf 16309215443) (lf 9371765730346996776988) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867061) (lf 1117015864568119392) (lf 68727597867061) (lf 68727597867061)) (node (lf 3514795) (lf 138004279394360) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 136349106503747) (lf 140753461534830) (lf 1543626759)) (node (lf 1007679) (lf 95667981778972) (lf 1007679) (lf 1007679)) (node (lf 6510338127) (lf 7822338308443889827870) (lf 6510338127) (lf 6510338127)) (node (lf 16712114409) (lf 9371954912317672259668) (lf 16712114409) (lf 16712114409))) (node (node (lf 783713206245908618) (lf 11544100899) (lf 1108015258624950294) (lf 783713206245908618)) (node (lf 112713432342661) (lf 918833289694380084) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 963880282695057480) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 936833944040112140) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 100067235618870) (lf 8781713142954398154832) (lf 1368227)) (node (lf 130305886871749) (lf 9371657643955939688476) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 1008923975818674262) (lf 130307900154029) (lf 130307900154029)) (node (lf 3440961) (lf 17181925398) (lf 3440961) (lf 3440961))) (node (node (lf 131403384971407) (lf 963880284506996808) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426781003847) (lf 9298167905236374257692) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641074869) (lf 9150485879449511854132) (lf 136905641074869) (lf 136905641074869)) (node (lf 3309941) (lf 1130531062973005892) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1138699) (lf 107214061928476) (lf 108856349229064) (lf 1138699)) (node (lf 2056347) (lf 819742003264143390) (lf 2056347) (lf 2056347)) (node (lf 193520556818512) (lf 9150548917749667250206) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304224719085) (lf 130852286586990) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 46731190509573) (lf 112163273637964) (lf 8560181054193896308774) (lf 46731190509573)) (node (lf 127008023044231) (lf 1144014370574942262) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 139649252048974) (lf 7986798663) (lf 7986798663)) (node (lf 3211543) (lf 85221681070094) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113757855906) (lf 138550143057987) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 43435743043599) (lf 918828892453175324) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438291535) (lf 1135006073821823028) (lf 69826438291535) (lf 69826438291535)) (node (lf 3342663) (lf 1098968479434702884) (lf 3342663) (lf 3342663))) (node (node (lf 16308953267) (lf 1117004870861127756) (lf 16308953267) (lf 16308953267)) (node (lf 16711868629) (lf 95669055635486) (lf 16711868629) (lf 16711868629)) (node (lf 66528440279095) (lf 7896107283534492270646) (lf 66528440279095) (lf 66528440279095)) (node (lf 3539325) (lf 1130531063107223622) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138823) (lf 11543904291) (lf 1107999867945271376) (lf 1138823)) (node (lf 31339772796951) (lf 1144030862041055299) (lf 31339772796951) (lf 31339772796951)) (node (lf 12765696389844098957338) (lf 1116988375703683102) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 135805995245751) (lf 9372080996614564446262) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 95117487743109) (lf 107213659291678) (lf 1108019656671526920) (lf 95117487743109)) (node (lf 8523341879) (lf 136350717313144) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 112161864351820) (lf 1892581) (lf 1892581)) (node (lf 9445881521099197104318) (lf 138001997414408) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269899) (lf 109962706837576) (lf 1153030369411907652) (lf 1269899)) (node (lf 13490512069) (lf 139647641436238) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 819754099771097140) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326245) (lf 138002668584980) (lf 3326245) (lf 3326245))) (node (node (lf 8486322021408760414342) (lf 1116999922052169780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 123709085556881) (lf 810733700068573212) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986913395) (lf 1117004869451841612) (lf 7986913395) (lf 7986913395)) (node (lf 3359067) (lf 1098969578946330662) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 112163273441356) (lf 1099008061853302892) (lf 2483200005)) (node (lf 1107989974220161190) (lf 1144037459110920259) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305037) (lf 7896026205547059920926) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466164280) (lf 9150593979034708475980) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 43432789794827) (lf 963857187447791646) (lf 936838887815544854) (lf 43432789794827)) (node (lf 1630403) (lf 100067236249654) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1144013272673927220) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 17180876808) (lf 3260675) (lf 3260675))) (node (node (lf 1302673) (lf 136350985551907) (lf 1153035867104346182) (lf 1302673)) (node (lf 1053954476615417994) (lf 756691609286066204) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 954873083708735560) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 138001863180310) (lf 3424567) (lf 3424567))) (node (node (lf 130303739125925) (lf 1008906378532118582) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 7896125283639350624284) (lf 1744981) (lf 1744981)) (node (lf 112434528969722038816768052) (lf 1144050656471924856) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3309923) (lf 134150821412920) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764917767) (lf 139647641436227) (lf 140753864188020) (lf 4764917767)) (node (lf 1548459) (lf 918820095554846748) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 954849988058923038) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 9371954913417183887446) (lf 1024123) (lf 1024123))) (node (node (lf 114908697059469) (lf 11678318755) (lf 936838887815708708) (lf 114908697059469)) (node (lf 7822338331541218279556) (lf 1008905282241953844) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 1144024267790205000) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 1130533258238197772) (lf 3178765) (lf 3178765))) (node (node (lf 1315079680977813508) (lf 109962840309827) (lf 1153055658985029712) (lf 1315079680977813508)) (node (lf 130306960629957) (lf 819747501627588636) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 1117015864433901664) (lf 139104127393965) (lf 139104127393965)) (node (lf 3547567) (lf 137999715598372) (lf 3547567) (lf 3547567))) (node (node (lf 1071961176664260774) (lf 1135017065582231587) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426780905495) (lf 95668787200030) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 1008905279020580916) (lf 134705544077493) (lf 134705544077493)) (node (lf 3342711) (lf 1130534361507938372) (lf 3342711) (lf 3342711)))) (node (node (node (lf 2885804043) (lf 878301993364799516) (lf 936856480001851400) (lf 2885804043)) (node (lf 499741) (lf 954849992085504030) (lf 499741) (lf 499741)) (node (lf 1843423) (lf 9371954882630858309662) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 85221546491912) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10182981059645083369476) (lf 123158389915744) (lf 936856480001851448) (lf 10182981059645083369476)) (node (lf 8486466154191170060422) (lf 1008916277358231624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1117015864165466208) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 1044920335231418382) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 139651064381566) (lf 1368103) (lf 1368103)) (node (lf 61028197523471) (lf 1008900885000749084) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 100067235708982) (lf 131407344877742) (lf 131407344877742)) (node (lf 3375437) (lf 140748495478820) (lf 3375437) (lf 3375437))) (node (node (lf 64324987412501) (lf 117660831105102) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711868617) (lf 918828892587393054) (lf 16711868617) (lf 16711868617)) (node (lf 69826975031351) (lf 9371846809433940754486) (lf 69826975031351) (lf 69826975031351)) (node (lf 3441023) (lf 1130534361642156102) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548869) (lf 13087653923) (lf 140750777180230) (lf 548869)) (node (lf 93091568025198314593337380) (lf 138546787237955) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843413) (lf 1116987276192055326) (lf 1843413) (lf 1843413)) (node (lf 140204444672243) (lf 1008906378532208694) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 13624270987) (lf 954870333855924252) (lf 1044943972181000200) (lf 13624270987)) (node (lf 12685058221) (lf 1144001176435408926) (lf 12685058221) (lf 12685058221)) (node (lf 17248821457) (lf 98967590600756) (lf 17248821457) (lf 17248821457)) (node (lf 14093884496544902529118) (lf 16844505096) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 47830836371463) (lf 138549740404803) (lf 1044949469739221048) (lf 47830836371463)) (node (lf 40136939708425) (lf 954875280852942924) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 1144052855092527228) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 1107970730014720014) (lf 3359007) (lf 3359007))) (node (node (lf 96218610196615) (lf 900818886352986164) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712209) (lf 819750800162471964) (lf 1712209) (lf 1712209)) (node (lf 7449976913) (lf 1135007173333450806) (lf 7449976913) (lf 7449976913)) (node (lf 3408207) (lf 1130511269750145062) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597579) (lf 11678122051) (lf 1130533264412213352) (lf 1597579)) (node (lf 65424767508503) (lf 1117010368419266646) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810587) (lf 7527082316872943042590) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 1117002666804363336) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 95118293049477) (lf 810734797835231262) (lf 9076861010750892507148) (lf 95118293049477)) (node (lf 12819226783) (lf 100067102031926) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 138550143418492) (lf 1925351) (lf 1925351)) (node (lf 141304224751841) (lf 138004279394312) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 14832345229) (lf 11544059982) (lf 9076843027138708570180) (lf 14832345229)) (node (lf 14027399365) (lf 1144030863249358932) (lf 14027399365) (lf 14027399365)) (node (lf 136904835670185) (lf 1135006073687605300) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309863) (lf 130852286480404) (lf 3309863) (lf 3309863))) (node (node (lf 127554691580068) (lf 1144021519816441908) (lf 127554691580068) (lf 127554691580068)) (node (lf 1008921229187940496) (lf 9371756723147742019612) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880243) (lf 136351119769678) (lf 16577880243) (lf 16577880243)) (node (lf 3539291) (lf 140754334040102) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221798021) (lf 117657408552995) (lf 1130538762238869612) (lf 13221798021)) (node (lf 1405189058262908980) (lf 1144050657881211000) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 14832803997) (lf 900806792127774750) (lf 14832803997) (lf 14832803997)) (node (lf 136905775554793) (lf 1117015860944044110) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 96216999387271) (lf 1116979577060089886) (lf 1044942872669356054) (lf 96216999387271)) (node (lf 55531042086981) (lf 117659422294102) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 1008906383364194358) (lf 7852630117) (lf 7852630117)) (node (lf 3416479) (lf 85221546573836) (lf 3416479) (lf 3416479))) (node (node (lf 1843345) (lf 139649520484387) (lf 1153052359779008582) (lf 1843345)) (node (lf 59928820162629) (lf 7379409283991684235292) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501035) (lf 1135019267827138636) (lf 8389501035) (lf 8389501035)) (node (lf 3359035) (lf 129752774836246) (lf 3359035) (lf 3359035))) (node (node (lf 1062952877763674276) (lf 1135007169977434147) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1531270608053633044) (lf 963856087936253980) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 139104664576181) (lf 7896026217641687826484) (lf 139104664576181) (lf 139104664576181)) (node (lf 3342697) (lf 17180876856) (lf 3342697) (lf 3342697)))) (node (node (node (lf 108862792384647) (lf 92369446264860) (lf 936826793187459080) (lf 108862792384647)) (node (lf 1564827) (lf 1116978479159509020) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 1144001175227056158) (lf 17114603743) (lf 17114603743)) (node (lf 2089211) (lf 10402881544) (lf 2089211) (lf 2089211))) (node (node (lf 3422740499) (lf 107214464679988) (lf 8707800041680603316260) (lf 3422740499)) (node (lf 47834058006599) (lf 918834389206007862) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1117004869049188428) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 1107970729880502284) (lf 3244303) (lf 3244303))) (node (node (lf 125905692598437) (lf 123156980039715) (lf 1153056760107286632) (lf 125905692598437)) (node (lf 8707854109071898132620) (lf 1116985077034582044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 1144052855360962684) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3293509) (lf 936838892849070116) (lf 3293509) (lf 3293509))) (node (node (lf 1466419) (lf 954875284275494988) (lf 1466419) (lf 1466419)) (node (lf 16577650899) (lf 92369580572702) (lf 16577650899) (lf 16577650899)) (node (lf 9298262528114529304756) (lf 9298167918430513791028) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3219847) (lf 140750642249755) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 85771571191836) (lf 1130531063778312272) (lf 548883)) (node (lf 103366241173668) (lf 963886874261880899) (lf 103366241173668) (lf 103366241173668)) (node (lf 16711950537) (lf 819750800296689694) (lf 16711950537) (lf 16711950537)) (node (lf 140204444672215) (lf 9150539923744552026166) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 42333143932933) (lf 1008913529384468508) (lf 1071971067906097160) (lf 42333143932933)) (node (lf 16980091053) (lf 100066833596470) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 116559776645204) (lf 843877) (lf 843877)) (node (lf 141304358953151) (lf 10402332680) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10256777044238822162438) (lf 11678351395) (lf 1108015258624950328) (lf 10256777044238822162438)) (node (lf 57729796874309) (lf 1135019265948090444) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 11678351438) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 91269867290644) (lf 3490079) (lf 3490079))) (node (node (lf 127004935774343) (lf 954862082686738484) (lf 127004935774343) (lf 127004935774343)) (node (lf 5436465225) (lf 963865988238589980) (lf 5436465225) (lf 5436465225)) (node (lf 909393) (lf 1008916279371497544) (lf 909393) (lf 909393)) (node (lf 3424597) (lf 1130517866820010022) (lf 3424597) (lf 3424597)))) (node (node (node (lf 872488965) (lf 100065222352950) (lf 1130537662458789992) (lf 872488965)) (node (lf 135801968418983) (lf 1144031966183538774) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 9150395795362336374814) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 9298167929425630068808) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6346382602072256233604) (lf 819741998096760862) (lf 9076861011850404134926) (lf 6346382602072256233604)) (node (lf 175926021685304) (lf 116559776448596) (lf 175926021685304) (lf 175926021685304)) (node (lf 1990891) (lf 918833291304992820) (lf 1990891) (lf 1990891)) (node (lf 141304291852512) (lf 138004682096648) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 10551960982613777399830) (lf 117659288232022) (lf 1153052359644790852) (lf 10551960982613777399830)) (node (lf 1044949476249747652) (lf 1144031962760986710) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150634525732254580904) (lf 963870387358842934) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244331) (lf 138005219033108) (lf 3244331) (lf 3244331))) (node (node (lf 1342130965958639626) (lf 107214598160438) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14430150867) (lf 8264961085922410414108) (lf 14430150867) (lf 14430150867)) (node (lf 66528306159701) (lf 1008923975952891990) (lf 66528306159701) (lf 66528306159701)) (node (lf 3440993) (lf 138001997414456) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1543577607) (lf 123154966773827) (lf 1130537662861443182) (lf 1543577607)) (node (lf 1007677) (lf 711654512695427100) (lf 1007677) (lf 1007677)) (node (lf 9298167940976408625308) (lf 9298059819944828796958) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16712130793) (lf 8265105231896812109908) (lf 16712130793) (lf 16712130793))) (node (node (lf 6420178585566483398790) (lf 1135014319085289502) (lf 1098992666072973334) (lf 6420178585566483398790)) (node (lf 97926681115941660810297348) (lf 139649654849662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 918844286421270600) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 882790748511567884) (lf 3547567) (lf 3547567))) (node (node (lf 352291) (lf 98967723991092) (lf 8781695128555888640080) (lf 352291)) (node (lf 12249124497688531386436) (lf 8264852999531353325596) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389501005) (lf 1117009267364134996) (lf 8389501005) (lf 8389501005)) (node (lf 3350935) (lf 135250333057046) (lf 3350935) (lf 3350935))) (node (node (lf 1062952877763625100) (lf 918844288233209928) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443416773) (lf 8265105201110486532124) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028021) (lf 9371765743541136310324) (lf 139104933028021) (lf 139104933028021)) (node (lf 3482023) (lf 936856485035114564) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989884648439812) (lf 107213927710748) (lf 17180049416) (lf 1188989884648439812)) (node (lf 2056371) (lf 94568604368926) (lf 2056371) (lf 2056371)) (node (lf 1144037465621446814) (lf 9298113863140357341214) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1711436586065756268) (lf 90170356359204) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 29139004465171) (lf 112161460944931) (lf 1153035864822644772) (lf 29139004465171)) (node (lf 98530627489893313900199942) (lf 1008906381753581622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986864231) (lf 123156577386574) (lf 7986864231) (lf 7986864231)) (node (lf 3277077) (lf 85221680791566) (lf 3277077) (lf 3277077))) (node (node (lf 99517413499013) (lf 136351119769667) (lf 1153056760912593012) (lf 99517413499013)) (node (lf 44535523106831) (lf 810742501396086812) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449960527) (lf 963869287981432884) (lf 7449960527) (lf 7449960527)) (node (lf 3227975) (lf 1130531060825522212) (lf 3227975) (lf 3227975))) (node (node (lf 12148170899) (lf 1008918477656555596) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951430) (lf 1116985077168799774) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440377399) (lf 9372080995515052818484) (lf 66528440377399) (lf 66528440377399)) (node (lf 3441021) (lf 936857584546742342) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204357) (lf 11275624592) (lf 1130534362313244752) (lf 1204357)) (node (lf 1098981675319574692) (lf 1117009263874179139) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1117015867253227720) (lf 954858789118050334) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 136905775308983) (lf 9371954895824997842998) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 112709673787531) (lf 1135014318951071772) (lf 140753058463752) (lf 112709673787531)) (node (lf 516127) (lf 116559508013140) (lf 516127) (lf 516127)) (node (lf 843811) (lf 98967724818484) (lf 843811) (lf 843811)) (node (lf 9445881521099734106334) (lf 138001863180296) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1286299) (lf 107214464712756) (lf 7674737355146901635140) (lf 1286299)) (node (lf 12101532530700077023300) (lf 123154966773838) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8121032805) (lf 136351120195704) (lf 8121032805) (lf 8121032805)) (node (lf 3227941) (lf 138001863180308) (lf 3227941) (lf 3227941))) (node (node (lf 127005875298439) (lf 1008905279020490804) (lf 127005875298439) (lf 127005875298439)) (node (lf 6510223437) (lf 1144009973333737500) (lf 6510223437) (lf 6510223437)) (node (lf 860241) (lf 112161863614540) (lf 860241) (lf 860241)) (node (lf 3408215) (lf 1130533259983028262) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 109964250185800) (lf 140754334580840) (lf 1409392645)) (node (lf 135252682399922) (lf 1135030262339436640) (lf 135252682399922) (lf 135252682399922)) (node (lf 2056395) (lf 7527091324072197799966) (lf 2056395) (lf 2056395)) (node (lf 66528440295481) (lf 1117004865827618892) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7527046286980775231620) (lf 107212987547678) (lf 140751447654420) (lf 7527046286980775231620)) (node (lf 614467) (lf 138550009004156) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1008905283852566580) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 135250333057032) (lf 3195139) (lf 3195139))) (node (node (lf 999903581552459918) (lf 123156846370912) (lf 8781587036667273412678) (lf 999903581552459918)) (node (lf 15772262603) (lf 1135043455203901560) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1144014372453990454) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 137999849668630) (lf 3424565) (lf 3424565))) (node (node (lf 11745452171) (lf 963877534855512118) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 7527172387765978988572) (lf 14430134419) (lf 14430134419)) (node (lf 66528305913909) (lf 1135030263077634144) (lf 66528305913909) (lf 66528305913909)) (node (lf 3539297) (lf 129752774836280) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617368583) (lf 136352529252472) (lf 140754334629998) (lf 2617368583)) (node (lf 94905178124558540946620442) (lf 810733704497758236) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 8265060166213724373022) (lf 8523620447) (lf 8523620447)) (node (lf 17249018089) (lf 9372081013107238862932) (lf 17249018089) (lf 17249018089))) (node (node (lf 783713206245908614) (lf 11544101027) (lf 140753326931990) (lf 783713206245908614)) (node (lf 117111478853765) (lf 98965710815284) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 1008916278968844360) (lf 15638241477) (lf 15638241477)) (node (lf 3260681) (lf 1044920335097200652) (lf 3260681) (lf 3260681))) (node (node (lf 1400995) (lf 107214598946870) (lf 9076861048134287851600) (lf 1400995)) (node (lf 130306155323589) (lf 94569275555868) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 1117010366875762774) (lf 139104127590605) (lf 139104127590605)) (node (lf 3473729) (lf 747687708499165220) (lf 3473729) (lf 3473729))) (node (node (lf 105015105872015) (lf 1008916280780783688) (lf 105015105872015) (lf 105015105872015)) (node (lf 47834326425623) (lf 9371954881531346681884) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461525) (lf 9298059832039456702516) (lf 139104664461525) (lf 139104664461525)) (node (lf 3211639) (lf 1062957274601717828) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1006739467) (lf 810733699330375708) (lf 114354578456584) (lf 1006739467)) (node (lf 9224227824150015983770) (lf 900806796556959774) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 23623114846) (lf 9371909846634584522782) (lf 23623114846) (lf 23623114846)) (node (lf 141304224653533) (lf 138005084799003) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 46732801187861) (lf 13087604814) (lf 1153035864956862502) (lf 46732801187861)) (node (lf 1035945575462789314) (lf 918844284810657864) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 1135023665605214292) (lf 7986798631) (lf 7986798631)) (node (lf 3277079) (lf 882790748645785614) (lf 3277079) (lf 3277079))) (node (node (lf 8412490009117514285188) (lf 138551552753788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 61028197556239) (lf 94568469610524) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773485231) (lf 1144013273076580404) (lf 140203773485231) (lf 140203773485231)) (node (lf 3375433) (lf 1130537657895387172) (lf 3375433) (lf 3375433))) (node (node (lf 16308920467) (lf 1144026463994478659) (lf 16308920467) (lf 16308920467)) (node (lf 1761493) (lf 810742501530304542) (lf 1761493) (lf 1761493)) (node (lf 66528440148023) (lf 8265042165009354391606) (lf 66528440148023) (lf 66528440148023)) (node (lf 3359103) (lf 1062958374113345606) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204359) (lf 11544060048) (lf 1130538760359821392) (lf 1204359)) (node (lf 65424767508531) (lf 1144030866671910996) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827037) (lf 1135002774213197854) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 918844280381472840) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 112709673787525) (lf 94568603475998) (lf 140753863868424) (lf 112709673787525)) (node (lf 8523341855) (lf 138549740568700) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 11678318670) (lf 1925349) (lf 1925349)) (node (lf 9408965512754617893054) (lf 114359611817992) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286173) (lf 109964250415176) (lf 8560226106682844512324) (lf 1286173)) (node (lf 128106595147973) (lf 963886878154211412) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 900818893063913524) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162407) (lf 127553751547924) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707295297670) (lf 1135006070465789987) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123159329734856) (lf 7896017197248293535772) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896691) (lf 1135019267961356364) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 1130537658029604902) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 9664315427) (lf 1130537662727225452) (lf 4630683653)) (node (lf 3825655861) (lf 1144037463741677664) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 8264961087021922041886) (lf 16980386013) (lf 16980386013)) (node (lf 1693419988264583224) (lf 9298167931624653324364) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 43432789794823) (lf 963877533244899358) (lf 140748494503958) (lf 43432789794823)) (node (lf 1663171) (lf 109962840899656) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 900819992307105846) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 17181925384) (lf 3293443) (lf 3293443))) (node (node (lf 1843359) (lf 136350985551939) (lf 9076843028238220197958) (lf 1843359)) (node (lf 1679437) (lf 774706007795548188) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1008916279237279816) (lf 15906726091) (lf 15906726091)) (node (lf 3178809) (lf 108862053597206) (lf 3178809) (lf 3178809))) (node (node (lf 103915460010125) (lf 1008913531129298998) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 8265060165114212745244) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 1144052855495180412) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342691) (lf 138005084799032) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4765048839) (lf 139651064135806) (lf 140754334679156) (lf 4765048839)) (node (lf 1548443) (lf 85771571281948) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 963857187447881758) (lf 6376054815) (lf 6376054815)) (node (lf 1040507) (lf 9372062999808240975958) (lf 1040507) (lf 1040507))) (node (node (lf 14026940559) (lf 13087654056) (lf 7674728330355460833316) (lf 14026940559)) (node (lf 8412634141899923931268) (lf 1116991673299042356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 112161460961356) (lf 15906676901) (lf 15906676901)) (node (lf 3195149) (lf 1071941932861472780) (lf 3195149) (lf 3195149))) (node (node (lf 1315106069256880132) (lf 109964250431560) (lf 1153056758496673872) (lf 1315106069256880132)) (node (lf 130305886822541) (lf 918826693429919772) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 1135030262943416416) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3178821) (lf 882795697320525860) (lf 3178821) (lf 3178821))) (node (node (lf 1071952929991475342) (lf 1135017065582231619) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856248672326) (lf 810740302507048990) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298276040563618513108) (lf 8265096207105371308084) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3408249) (lf 1098986071620747332) (lf 3408249) (lf 3408249)))) (node (node (node (lf 5033287691) (lf 900827138327379996) (lf 1044942872669356040) (lf 5033287691)) (node (lf 1024061) (lf 963857191340261406) (lf 1024061) (lf 1024061)) (node (lf 15101321425) (lf 9298275992726942973982) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513900345000124) (lf 85221680726024) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30238650327059) (lf 136350717116451) (lf 1044942872669356088) (lf 30238650327059)) (node (lf 1035945575395639430) (lf 1117002668415320136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1135030262674980960) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 1062934733740933134) (lf 3391773) (lf 3391773))) (node (node (lf 1324087979878400006) (lf 819754091852234787) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 100949364644900102929465414) (lf 1116987276057837596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139654017663150) (lf 954863188238303286) (lf 139654017663150) (lf 139654017663150)) (node (lf 3391821) (lf 140754334023716) (lf 3391821) (lf 3391821))) (node (node (lf 31339638464533) (lf 123151745400899) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761481) (lf 94568603828254) (lf 1761481) (lf 1761481)) (node (lf 113039213253971786519593046) (lf 918834384776822838) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (node (lf 3473791) (lf 1098987171132375110) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 90119) (lf 107214463729699) (lf 140750776918086) (lf 90119)) (node (lf 93091568025198314593337364) (lf 138551552344142) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711852233) (lf 1135001674701570078) (lf 16711852233) (lf 16711852233)) (node (lf 136905775538391) (lf 1116992771199713334) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7453250302387237781643) (lf 963877533110681628) (lf 1107994367903711240) (lf 7453250302387237781643)) (node (lf 12685058205) (lf 11544101008) (lf 12685058205) (lf 12685058205)) (node (lf 1843409) (lf 100067102228534) (lf 1843409) (lf 1843409)) (node (lf 14093884496544902398014) (lf 90170355646472) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 47832447049751) (lf 138551552704636) (lf 1098992666072973368) (lf 47832447049751)) (node (lf 57729796874311) (lf 963882480107700300) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 98967724851252) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 140754333843470) (lf 3408159) (lf 3408159))) (node (node (lf 127005338443943) (lf 900827139937992756) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412365) (lf 918829991964803100) (lf 53331750412365) (lf 53331750412365)) (node (lf 909421) (lf 1144014372588208182) (lf 909421) (lf 909421)) (node (lf 3457359) (lf 891803996086911014) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 13087654032) (lf 1071984265065775208) (lf 1597587)) (node (lf 65424633159703) (lf 1135024762163740739) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 810734799580200990) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968232630) (lf 1144024264971239496) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 112710479093893) (lf 810734798842003486) (lf 7674584203072756809742) (lf 112710479093893)) (node (lf 17114325167) (lf 109962706681928) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 139649655046270) (lf 1990887) (lf 1990887)) (node (lf 1157564759124410592) (lf 129752774836232) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 990895282651873420) (lf 13087637582) (lf 1153049061109858372) (lf 990895282651873420)) (node (lf 128107132035269) (lf 1008923973939626070) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425608) (lf 918834391085056054) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326247) (lf 138004682096660) (lf 3326247) (lf 3326247))) (node (node (lf 127554691580068) (lf 900819985864613942) (lf 127554691580068) (lf 127554691580068)) (node (lf 1728595) (lf 7527091322972686172188) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 138550143057998) (lf 16309182643) (lf 16309182643)) (node (lf 3318163) (lf 107762541953080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 107763146522757) (lf 117657408553027) (lf 140753327317100) (lf 107763146522757)) (node (lf 516157) (lf 1144052852273938467) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 7822320294045380313118) (lf 16980353229) (lf 16980353229)) (node (lf 16712130805) (lf 1135030259721961550) (lf 16712130805) (lf 16712130805))) (node (node (lf 96217938927759) (lf 1116999920575774750) (lf 140750642249750) (lf 96217938927759)) (node (lf 46734412128261) (lf 123156980432992) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 1116992774421282870) (lf 7315693637) (lf 7315693637)) (node (lf 3449251) (lf 738675560435449868) (lf 3449251) (lf 3449251))) (node (node (lf 123155906789520) (lf 139649520484419) (lf 1153055658313941062) (lf 123155906789520)) (node (lf 44535388872717) (lf 7526983236581629083676) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 123156845822030) (lf 7315742797) (lf 7315742797)) (node (lf 3391803) (lf 130852286480406) (lf 3391803) (lf 3391803))) (node (node (lf 1062944631225090188) (lf 1135014320695902262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531287650685304852) (lf 1008892084881047580) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 134706483601589) (lf 8264961099116549947444) (lf 134706483601589) (lf 134706483601589)) (node (lf 3285391) (lf 17181925432) (lf 3285391) (lf 3285391)))) (node (node (node (lf 145136138895364) (lf 107213659275292) (lf 107756703105032) (lf 145136138895364)) (node (lf 2056383) (lf 1134992877669023772) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 7896161313535881281566) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 85221547401228) (lf 2056435) (lf 2056435))) (node (node (lf 5570224147) (lf 100066832859171) (lf 8781587017975575740452) (lf 5570224147)) (node (lf 56630151028807) (lf 100065222443062) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986815079) (lf 1135019267558703180) (lf 7986815079) (lf 7986815079)) (node (lf 3293455) (lf 140747891376140) (lf 3293455) (lf 3293455))) (node (node (lf 99517145063557) (lf 123156980039747) (lf 9076870070726705397868) (lf 99517145063557)) (node (lf 8707854107422429315212) (lf 1134999475544096796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 918833291707646004) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3342661) (lf 936838890701586468) (lf 3342661) (lf 3342661))) (node (node (lf 3691421747) (lf 963882476215304259) (lf 3691421747) (lf 3691421747)) (node (lf 14967038151) (lf 954855490583167006) (lf 14967038151) (lf 14967038151)) (node (lf 9298276040562678857908) (lf 9371954894725486215220) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3375485) (lf 140750642962500) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212853870620) (lf 1062963871671484496) (lf 77978150488493595035746308)) (node (lf 1098981675319574692) (lf 963886881576763476) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1843401) (lf 900815593589506078) (lf 1843401) (lf 1843401)) (node (lf 140204444672183) (lf 9298113876334496874550) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1206980094170578948) (lf 1116978477548462108) (lf 1107999865461932040) (lf 1206980094170578948)) (node (lf 16980091037) (lf 109962438246472) (lf 16980091037) (lf 16980091037)) (node (lf 827459) (lf 123156846411872) (lf 827459) (lf 827459)) (node (lf 141304358887647) (lf 16844783624) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269787) (lf 11678351523) (lf 140753461166136) (lf 1269787)) (node (lf 44535120437257) (lf 1144026465202847820) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 116559910895700) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 10402332692) (lf 3522847) (lf 3522847))) (node (node (lf 100617059360903) (lf 954870335466537012) (lf 100617059360903) (lf 100617059360903)) (node (lf 6510223439) (lf 1008901984512376860) (lf 6510223439) (lf 6510223439)) (node (lf 7315726417) (lf 1117002670428586056) (lf 7315726417) (lf 7315726417)) (node (lf 3473749) (lf 1044926383417786406) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409359877) (lf 107214598701110) (lf 1108013062084804712) (lf 1409359877)) (node (lf 135802505322663) (lf 1117015860944044067) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 9297969747952281223198) (lf 1728715) (lf 1728715)) (node (lf 2039929) (lf 9298276015816687157320) (lf 2039929) (lf 2039929))) (node (node (lf 7526974222789667537028) (lf 878301993499017246) (lf 936838887815544852) (lf 7526974222789667537028)) (node (lf 1597507) (lf 117659288076374) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 98967321428020) (lf 1925315) (lf 1925315)) (node (lf 141304157634784) (lf 134150821412872) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 10551960982613777399822) (lf 117659287601219) (lf 1153055658179723332) (lf 10551960982613777399822)) (node (lf 5302231115) (lf 1117015862554853472) (lf 5302231115) (lf 5302231115)) (node (lf 1117020816129196200) (lf 1008906383632629814) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3309867) (lf 17181925396) (lf 3309867) (lf 3309867))) (node (node (lf 11745468587) (lf 954863182198366262) (lf 11745468587) (lf 11745468587)) (node (lf 16309199059) (lf 9150404801462079504412) (lf 16309199059) (lf 16309199059)) (node (lf 68727329415253) (lf 1117010367009980502) (lf 68727329415253) (lf 68727329415253)) (node (lf 3473761) (lf 114359611818040) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2617319431) (lf 123158389719136) (lf 1108016360619688046) (lf 2617319431)) (node (lf 516147) (lf 92369446895644) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 9371846796239801221150) (lf 1826911) (lf 1826911)) (node (lf 141303956283625) (lf 9150593983432754987092) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 711647915559436422) (lf 1144001175226966046) (lf 140751447654422) (lf 711647915559436422)) (node (lf 97926681115943859833552900) (lf 819754097892048948) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 109962437705800) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 891797947766325260) (lf 3383707) (lf 3383707))) (node (node (lf 417827) (lf 107214464729140) (lf 9076843033735778336848) (lf 417827)) (node (lf 12248998395249496195084) (lf 9150296715071022415900) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139104127639757) (lf 1135023665873649748) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375425) (lf 138005219033110) (lf 3375425) (lf 3375425))) (node (node (lf 96218744414351) (lf 109964249645128) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364932) (lf 9371909845535072895004) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205973) (lf 7527172400960118521908) (lf 136905641205973) (lf 136905641205973)) (node (lf 3178869) (lf 1130517868833275972) (lf 3178869) (lf 3178869)))) (node (node (node (lf 145140366778374) (lf 95667980886044) (lf 936838887815544840) (lf 145140366778374)) (node (lf 1400987) (lf 95668115996702) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 9371900839435329765406) (lf 1843297) (lf 1843297)) (node (lf 1711436586065756220) (lf 91269867986982) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 46731190509587) (lf 112161461657676) (lf 9076861023945032040484) (lf 46731190509587)) (node (lf 98531217785703672605851654) (lf 1116992772810670134) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 136350717116494) (lf 7449927751) (lf 7449927751)) (node (lf 3293461) (lf 738675560569667598) (lf 3293461) (lf 3293461))) (node (node (lf 125906229502117) (lf 136352529498232) (lf 125906229502117) (lf 125906229502117)) (node (lf 61028331806735) (lf 819749700650844188) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449927759) (lf 1008905284255219764) (lf 7449927759) (lf 7449927759)) (node (lf 3260743) (lf 1062939682415673380) (lf 3260743) (lf 3260743))) (node (node (lf 16308936883) (lf 1008918473160097859) (lf 16308936883) (lf 16308936883)) (node (lf 15101255893) (lf 1134999475678314526) (lf 15101255893) (lf 15101255893)) (node (lf 69827109511255) (lf 7527172402059630149686) (lf 69827109511255) (lf 69827109511255)) (node (lf 3473789) (lf 1130517868967493702) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335429) (lf 11275468867) (lf 1098992668690514000) (lf 1335429)) (node (lf 134153036538020) (lf 1135023662652096579) (lf 134153036538020) (lf 134153036538020)) (node (lf 778323) (lf 963865988372807710) (lf 778323) (lf 778323)) (node (lf 140204310421719) (lf 9298276005921082507318) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 95118293049483) (lf 1144000075715338268) (lf 1108015258624950280) (lf 95118293049483)) (node (lf 1040447) (lf 117659019640918) (lf 1040447) (lf 1040447)) (node (lf 942147) (lf 100067236446262) (lf 942147) (lf 942147)) (node (lf 9445881521099734106302) (lf 108862053597192) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302683) (lf 100067101294627) (lf 8560181070686570725444) (lf 1302683)) (node (lf 12101532526851584983048) (lf 136349106503758) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8121032777) (lf 138550143451260) (lf 8121032777) (lf 8121032777)) (node (lf 3260709) (lf 108862053597204) (lf 3260709) (lf 3260709))) (node (node (lf 8486322024707362447522) (lf 1008913530995081268) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6510223433) (lf 6715425576528734748700) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479568) (lf 963882482120966220) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 3424599) (lf 1071947981182058534) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 112159850332195) (lf 1071986464089030764) (lf 2483134469)) (node (lf 135252212596902) (lf 1135030259721961539) (lf 135252212596902) (lf 135252212596902)) (node (lf 1663131) (lf 819741998834958366) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 8265096220299510841420) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7527046286980976582788) (lf 954849988058832926) (lf 1108015258624950292) (lf 7527046286980976582788)) (node (lf 680003) (lf 139649520631934) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 1116991674909655092) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 138005219033096) (lf 3219847) (lf 3219847))) (node (node (lf 1302685) (lf 123156845822019) (lf 9002947965552190685254) (lf 1302685)) (node (lf 13758980235) (lf 1144050654458658936) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 918844286689706056) (lf 7315742795) (lf 7315742795)) (node (lf 3522869) (lf 16844783638) (lf 3522869) (lf 3522869))) (node (node (lf 15772016811) (lf 1008906378532012067) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 8265042150715703230492) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 1144037462332391520) (lf 68727329169461) (lf 68727329169461)) (node (lf 3162467) (lf 130852286480440) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764852231) (lf 138548129792067) (lf 1108019659154571380) (lf 4764852231)) (node (lf 1564861) (lf 819740903752515612) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 9298077834343338311710) (lf 6510338079) (lf 6510338079)) (node (lf 1153058410315284712) (lf 9150593984532266614870) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 783713206178758790) (lf 13087637672) (lf 140753863868438) (lf 783713206178758790)) (node (lf 117111747289221) (lf 954862086713409588) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 1117002670025932872) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 1130531059214909452) (lf 3293449) (lf 3293449))) (node (node (lf 1466531) (lf 109962840309795) (lf 1153051260938453072) (lf 1466531)) (node (lf 114912724033677) (lf 95668787183644) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 1135024765385277526) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506497) (lf 1130494776941264932) (lf 3506497) (lf 3506497))) (node (node (lf 131403384938639) (lf 1117002666804314147) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003799) (lf 9372080982320913285148) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461493) (lf 8265060178308352278580) (lf 139104664461493) (lf 139104664461493)) (node (lf 3252619) (lf 1130533261996294212) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2885787659) (lf 878300893853155356) (lf 127550328602632) (lf 2885787659)) (node (lf 1548349) (lf 918821195066474526) (lf 1548349) (lf 1548349)) (node (lf 193520556818512) (lf 9150593953745941037086) (lf 193520556818512) (lf 193520556818512)) (node (lf 139104664527069) (lf 138005219033115) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10182836931262867980292) (lf 116561320149076) (lf 9076861025044543668262) (lf 10182836931262867980292)) (node (lf 963880284776317062) (lf 109960827093064) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 1144030864859971668) (lf 6912794663) (lf 6912794663)) (node (lf 3293463) (lf 891797947900542990) (lf 3293463) (lf 3293463))) (node (node (lf 8412526037914533249156) (lf 139649654702115) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 61029271330887) (lf 954857689472204828) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203773452463) (lf 900819992709759030) (lf 140203773452463) (lf 140203773452463)) (node (lf 3457353) (lf 1107975678689460260) (lf 3457353) (lf 3457353))) (node (node (lf 8929043885775664726162) (lf 116561319460942) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950551) (lf 819749700785061918) (lf 16711950551) (lf 16711950551)) (node (lf 69826975260759) (lf 9150485880549023481910) (lf 69826975260759) (lf 69826975260759)) (node (lf 3383707) (lf 1130533262130511942) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 11543904323) (lf 140751448268880) (lf 1335431)) (node (lf 65425170178103) (lf 1008923970718318659) (lf 65425170178103) (lf 65425170178103)) (node (lf 1810643) (lf 1144009973467955230) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 9150503904843137646664) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 95118293082253) (lf 107213927727134) (lf 140753998102536) (lf 95118293082253)) (node (lf 12819292335) (lf 139649252196478) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 117659422490710) (lf 1990885) (lf 1990885)) (node (lf 141304359002361) (lf 138002668584968) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 33537050976269) (lf 112161729380387) (lf 9002947964452679057476) (lf 33537050976269)) (node (lf 14027399367) (lf 1008922874427998292) (lf 14027399367) (lf 14027399367)) (node (lf 128108608430249) (lf 918833291573428276) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211559) (lf 138004279394324) (lf 3211559) (lf 3211559))) (node (node (lf 128104447402149) (lf 1135006070465912884) (lf 128104447402149) (lf 128104447402149)) (node (lf 1008921229187940496) (lf 8264952078723155656732) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662547) (lf 1144026467216113740) (lf 16443662547) (lf 16443662547)) (node (lf 3440987) (lf 1107976778201088038) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 9664315459) (lf 1108015258624950299) (lf 4630814725)) (node (lf 66524279136309) (lf 1135043453861691459) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304989) (lf 9150404802561591132190) (lf 15101304989) (lf 15101304989)) (node (lf 1693419988264484920) (lf 9371954907919625748556) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1215988393071165446) (lf 1008893184392323102) (lf 114354578456598) (lf 1215988393071165446)) (node (lf 1728707) (lf 112161864155212) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 918834390816620598) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 698136016963354636) (lf 3318163) (lf 3318163))) (node (node (lf 15100797073) (lf 136352529481848) (lf 1153049061244076102) (lf 15100797073)) (node (lf 59928551710789) (lf 783713207050289180) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 954875282731991116) (lf 16040943819) (lf 16040943819)) (node (lf 3211577) (lf 114359611818006) (lf 3211577) (lf 3211577))) (node (node (lf 130304812884133) (lf 1116992771199516707) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135158293) (lf 9150503880653881835548) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320661) (lf 7379517383576880857140) (lf 136905641320661) (lf 136905641320661)) (node (lf 3178857) (lf 135250333057080) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208351879) (lf 711654507528044572) (lf 140753998405750) (lf 11208351879)) (node (lf 2056381) (lf 954848892573876252) (lf 2056381) (lf 2056381)) (node (lf 8523604047) (lf 1008893184392675358) (lf 8523604047) (lf 8523604047)) (node (lf 1007731) (lf 9298276029010826690656) (lf 1007731) (lf 1007731))) (node (node (lf 14026940557) (lf 98967321215011) (lf 7674737337554715590692) (lf 14026940557)) (node (lf 8412670170696942895236) (lf 1135006071808557108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 954875282463555660) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 1130534357749841932) (lf 3244301) (lf 3244301))) (node (node (lf 10773348927598900822020) (lf 13087653966) (lf 9076861061328427384936) (lf 10773348927598900822020)) (node (lf 8707854109071898132676) (lf 92369446354972) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 1144037462198173792) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3195205) (lf 891802896575283236) (lf 3195205) (lf 3195205))) (node (node (lf 1071961176664260750) (lf 1135017070347386952) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12617996332616565440534) (lf 819747501761806366) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298276040563618513076) (lf 8265105214304626065460) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3424633) (lf 1130537660042870852) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9597722763) (lf 918841536836894748) (lf 1107993268392067080) (lf 9597722763)) (node (lf 4094074909) (lf 1008893187614048286) (lf 4094074909) (lf 4094074909)) (node (lf 15101305041) (lf 9372062969021915398174) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513899808129212) (lf 10402037768) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 47830836371475) (lf 136350717468792) (lf 140750642249784) (lf 47830836371475)) (node (lf 1646665) (lf 1135017066924834888) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1144037461929738336) (lf 15638257831) (lf 15638257831)) (node (lf 3440925) (lf 1071941932995690510) (lf 3440925) (lf 3440925))) (node (node (lf 1324114368157466630) (lf 819754092724666420) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 100948774286038799349235726) (lf 1135001674567352348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017630382) (lf 963870387493060662) (lf 139654017630382) (lf 139654017630382)) (node (lf 3457357) (lf 91269867438118) (lf 3457357) (lf 3457357))) (node (node (lf 64325255864357) (lf 123158389325902) (lf 64325255864357) (lf 64325255864357)) (node (lf 2040023) (lf 954857689606422558) (lf 2040023) (lf 2040023)) (node (lf 113039213253971786519593014) (lf 8265060179407863906358) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (node (lf 3506559) (lf 1130537660177088582) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p38011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x275c269859d0812178a039c109001e04a403980bb01ae429a978c4ff21da4ba497884ef21ce1a2c8da52f185660bc41e8862725bb1a2c96e52efa1d64bb695e90baa5d700bc85752e580a24b9403752df829608840c092df0e394ba6159862925360f4487384ef05e14b9e159814b09ee0604178821907a218a2972c4f725c7052c970c6d70f4e1c940bf52df8fc61b4403752dd8b0e439a96dc2210c6e080492592b0a5b3004401084df079a0b7a96bc6d100d94b563d38724a5a700cc16552d1897a1462967c55f259b12b42ee52cb8c4a15d425c52c9962e15c459b52c780c647ca962c59d09be12e2961c2b100b60c0c1ed876fa57a1dbc086518985724622960c22725614afe17f831b0a32130486e50a1806200b4850476fa55a1dba95ec4f307b60bc295dd2a500a21f0c95cc06d04731e9c36b4237846e098411c52b789a6194c296524d82924932958c14b25614ad639086e58fae1b92959d27f00d94ac6275805903010bd615d82f4a55f052c07182210302043439192ad8f8e1bd2955c06105f1085e0b38213842e096410951d580c64752954c3eb05e94a9e19384d50a4d179e211841d05461a622f0c60f0ddd159e2f3849f0bc1158e2b3849d0ac54a962748518a547138c0bc52a18b3a177a94fc29f046105760a4803702b918ae33286630d51189e31384a70c551d2e12a875b0e954a7611587fb0e771f8439d529b8a021a2c312529980fe02ba94bc11b022a02ba94ac3af0b514a4e3f287d0a52301fc067528f82aa06c4014528d89e6014493ac2ef24ea01ba93cc05124f14a2e1118180a513007c25c528789ee0bbe15982eea50b07ac13a528384ba09bc0e1528182a6141425c50f3809e0144879527f8afa1b42933c30924cd49f693e8adf0b622b5a93ec5b30b6a2c8a93dc06b0e271c4c939c7e50da5499e933927300d549e615982ef24ef01ac93ac76924e71f8c368527186260c1c74d526f835e0762936c38f152549ae7de81fd1e5549a61e187ed0f1b1f843c645a38972199c2d18438a4cf0acc0a5871d0ed206042fa82f0a4cb18dc3188fbea4c70ca429347e989f214a2362c7e90d8a1eac23a526184f60ab23efc7ed0c7a1b1e36387dea4bf0ac4165525d8e22496e3f18768a4b3109421b8360997b088c65e52578292057292ac1d90af5494e27c8526a49f199c92752518562130418682caa49f167c21c524d83fa130c01d815ea497091438e87e30e7949262ec867ca48f0cbc1a7524588d204d205bc46b05521a6a059c0b3002602da168c44105a20d82921c66508ce188434c52418baa170c25c523f8f621ecc3ab523d8cc6110c2e58680a4770f848e587088cff111c33f52398cc619f433f859d09b212e291bc6d30d6f003c35b86b4a46b14fc19d52338cca181434c84270b5148c623b8689245f1fd43d4522d854e1a72915c4d505b148a626b819f0a55489e261815c8ddf0a8c34b46bf8d7e1bba912c3eb05f5488e08e922188de051a90fc4d30a5148760f98274a4370aec19084fd05f548660f582328e7f482c39f521785120a340bc469d8cca1a723a0c7c70e81485615c8151008a00a2909c4db06b60b62908c7e50dd51f4e35f87d29e033c0477f8438a41f138c02282dca41b1e9c3b2520b8fca1c4a904c3210e3713f490246c38d861c6a043c11b010d481e15d82f6a40b0aec17c52038a06480628581daa3e70aec8f945e5841213842d085e4a3ff058c01451ef88ae11846a34705a3de1c128fec56903bd47ee1bf91f98d921c2a8c3c4dd0ac119b632d866c8f0f461c3c351f78a7615e28fac665033a1414284869ca3e7142c17c51f182a606728f7c7f70f5147b60d781de8f07114c1bf86cf8d9e1e0a8f5c2bb05f947a68e68476a3cf0aec28582fca3cb054c285819c875b0eb41e751e38ec21b7e3eb86de8ddb1bb407d51e18fee1e0a8efc0fb23bb1d8c8edc7c70dd91cde2ce85dc8d9b1b3439b51d98cc619fa8ebc7e50ebd4756285819aa3a71ea43c9c7f70f25474637e87aa8d931b243c346cf8d9e473e3d48476a39b460c3d551cb8d8e1e5a8e4c7650f4e1c628e3c44706cd471639a87e10dfd470e0d791948d2f199434b51c18ebe1f943e051bf822e046c067466f8b660a0433751bd8a76157a8ddc7350fc21fb28dcc1af03b546de27d85268a63126c312452f8a5e126c29851b5894e12b42bc51b3893612742bc51b18d961fc28d7c089235b150c8d051ab853a30ca3e5c6c90f9546a63fa87e6a34f197422f85710d09466e13f919aa34b08ec13481e2a34705540ab8274a34306bc0e4519f8cc60a342ad8680a33b196c337519b8cb616cc3375199a3160ab28cbc7510dfb1fac37e4729850a06bc0b0919506b20712359c6b30e5206b28cac161050a070a399c7eb0e65464e15e82bf087146461d483c6a31f07ac8c6c1af050a09d2090c1110241462e8c18750a313137c16f457f8e2215f63f1871c81ab15f4252857e81a7034c00d80d48eb31b343ac47b78d661edc24c51878f9a1ff28c2c167034d460e3f587e8a2fb19748be51818e9e45fe3fb8704a2fb11840898571053a1a24097917b8ffe1c363d9870c8feb1fdc3fa5179811207228bbc285038945d63fa87f70e9d1c06229845718c11b2e3658700a2e70e3c2298476a2e3044413d8120a2df044c22b8295025938d61c783951c69) (ReplayFast.packedGroup 6 0x18c42c8858b21da43a487290e709b2492e29d91d58ce61572871c0730a1e06aa3b4c073061647543b449d7a4fe019a17cc4fd05760be237cc059255d01ce87189d700e50be617f82f880e7498c86c90db20de013c871928b09a643a403990eb249642ba039c07321c61be427e82bb05fe4aa2945c6f924c6438c27e807305fe0684296456d809e13d4319856ca4c7438c37c84fd057601cc17f806305f148c622a9230801713b4005524b840218cc3a246f98df2275c87147b989960f042dd47458446492c03846e18fc61b8237cd0df0df241bc86c90db00ba01cc17f90e3060a068486e84d50a5a13ec875928b21751be683790e309fe498c03946018fee1d1412a400b8a6a18043ea87db0fca1d343dc86f90932002c086528b844a0f6c97590af01c604343e3c0670deb1bd43e386d4a4c70c1486e849589aa498a039c073092a018c837804921b2436c85d82210296000493f817c892b01cc24a90e282ff052c0bf52258b3a188a853c4d100dd1dbe10083c101f51d8e277837b05dd1bb6256857a892b41bc86f90bb092a436c02492eb0652104c1fe840921ba429c97590db0566012427f90af01c61bb487583db044a1dba376d0af21b64a2c912876321d21f1c10083c10dd94a2e857922521d2132c1e082cca44b134c2ce85e30bba18a40f58289041947563f186d10dd74bac0364495a0de436c86f84950dd5429e86c86f180da49fc35a46eb809242ec37590d909fe0acc97592b700d243a436986d90fca1d343af8773257a43ac326852d0976135486e92fb05991bae27b92de8d6b088497a4495809242ec159906f25d601b436c874d0ee64af4875864d0da21f8c37886d70f4e1c9436987e50dd61ad486d90af01c6475407d83bb244a0bc4176810b092a13dc00790d90176017c853522580920f4420a813d028a29d40838ae325ea062486c51d58c9a13ec10090e909a6149a039c07320dd3da60a991d48adb01c42cd86010ada1c9a7b3c615046d0b7e15c82de9ecb03043b6c6e50ed93d8e3f186f08e870ae4021874280e3052c03847d381c604323e8c4a9095600a23e4c2b3044e4af497a92d50ee11dee028806c8ecb1b4c036474985761344021831d0e870d7416e419d857613ec191922480e7438c039819c8e5713fc294471d8e3a1f8c368800080e7275c03946778af2180e30284b880e7260c039422f8b4209d2116c22d045e09d2039c491091a437c028807309fe436497592e100d501ce86f807321d60144247860280e7437c02884bb091e1234975927900d61b4c36c86d70da21f943a687a70fc61ad43b987250de20bc41e8807321b24b9c2ce867680e712ec29492eb097601cc33bd0e90996498c86e40738922123c2ce86290432060c85d807301c642ba301d2eb00d61b643a6877325d915b63a687da87d313cc15992bd07b61dc430187a70fb1066e0a9819a87b31f4c3b2419da1c6260c0ce433f8296013c038c4f5251501be29d8560800301bc0008070843b0ac401982cc833b067410e90d8859714ec2bd421d843a436a10fc4f90af5087686f84f700a24b7c85d419da1c6275c86d90e309fe054c19f92f321be014415984d10a863d9c7b192eb00d61b4c36c87e50e9a1d7c39587d10ee60f6410c819d24c6437416682cb07760cf41f490eb09e6087410f927905e20cbc22c83d308361e743d1879b0fd61ecc3fb87c90e921dec1a882ab0b2e09542b6814d00ee06b21f4c2191ed23d941f490e90cee4ba48764677895a16642ae866b047a16e21f4c59d25ee18a42ee82bf057a0fa433b843887b3437c02892eb00d61b5c3d387430db21d343b986d30fca1d7c97982b307b24bba97bc59d25f218a431292cb07d20a9c34d43d9a5d6134412281f907b24bdc87443d98b3a0f62979d0df21b60144975806b0dae1e9c39292f300a24bac03586d30fca1d7c27f92eb0c5e0acc268926321ba0b3416583bb067a4bf4875863321d243b433992cda59a157297ec4ff25d60acc268862f24c6437416683bb21da4be487492fb878242ba97cc59d0ce6177219fd0e313060cfa978c6fd0e0d4b760db8274a4e749cc3af521f829613d41138180930713f415d832305f10cfe87290df21b6438c02892eb00d61b5c3d3872525e2086497a90d909fe0cfc31786d90e9a1dcc15990bb257a43ac4c184ef21ce43b434580d5030646cc294498380a2438c975806b0db21d343b982b321764af436b87a70e4a4bc410c92f521b20cfc36887e30de21b4c3f286eb0d6a49e417883d121c613fc3178983243e43a412190af0426038c65592f901f5260e87590e309fe086431782b3030643b44c190e90b3a4b7431149838b564bdc857821301c601cc07d898325f30f0419490dca5ef080485743d98bc60eec1e683d8a5eb052c27b8180a5e30cfc317805125d601ac36b87a70e4a1b643a68773056642ec95e90eb25e24bce86c92e5829613dc0bf49d78caa43b21ecc2cd21b90cfe19f90eb00a24bac03586d90e9a1dcc15992ec867f193419f84ef21ce43b4244868b0d590cfe02892eb00d61b5c3d387430db21d3497290d921761dcc32692f121b6086412286d10fc61bc436987e50d6a1d7c1598f671ec649e417883d907aa275c66b8329081e437467d82cb067e106c3ce87eb0f5611ca4ebc1f921b608643268183215e038c100807321d2)) (q (ReplayFast.packedGroup 6 0x19a9a9c4cf24bd4d462be805921a54cfe27e933ea69f13340af5267899e499a9a6c4ef005a0dac93c4335866a15029a5c1eb04691cfe39f8244a6930c848a047178e2e03ea991d09726460c140219128a68f121c1d153458c9e45aa9a1c4d522514d06971806aa67f0c84943533d863a0b7299dc50b03314c8e84b82ff06120c149915339809649dc3b153378d624cd636d8090a6670cf41ce5331807a07f40af405980b208840c0532f89c205da996c65522d54cae0f5829f04694ca624d9204a64f0a148d0532581460d8a991d155225213543d9531fa63e457a990c4cf24ae4724166531f8b16459a98ec4ff09ae4c6e0cd819902ee436c0ba531989c605da98bc6df0d714c5627181748e2f476c38b531389160e8a1b4c59522a90d8e1b1842106d1439e34590e68fd713dc02e836b0fd54c4627b805d261f15f40bf51c18982470491351f183ae14148f847e583ae1f92986c2a104694c2e1db85a501d54c260718108a60f16f425c53058f5211d2981c4750e5a1eaa7b2c0571eca1d8a980c59500e54bfe0f5820ca5fb07cc92252fb836e12e28f1c4c700ea00e404891e324bd4be68d987e8a5ef13e42688528a4a30d1492852f58c9e4a8a979c2a304e94bbe21e8678a36b140c8f5405580aa46d2976c59d0c861baa975c43b06bd4ba629d87a4a5cf12fc31b8518a44f00e491352e189960b3296dc741001d4b5612b823aa58b4b1406052d389f6191491252cf95aa090c58b52cb891a497a962c6e50d7138a671481071bed4b0e549838b15314af627c852aa57718a431182a1256b11ac09a52ab866e021a7b0cf5f1ec210e2954d2ad001d469614f91a4a4cf0d1c92f52498ca60f3a923c05521c948d628182faa44f0d1c92847eb8fd648d28fac5210c9a194c2d484b8a36b4a5427b87eaa1cf46d437547f781824ad40bf47eb8ee61c9c0bf47e58a0a06623f1c65509291f868ed800e8faf142c17d47cd89ea499a3e4c50125951ef618592ba8e8b013c3a243e980b60fa23ddc15323e91ece15c90e68f63012c872456d844615b23d3c04f02fd1e9615c92c48f4701743e447a185664af235ac05d0d691e760a492268f37198c924475b870e491a097c113025d056e0a4815a82bf05240af41238222048a164c2b105910b3e15882ce8263044c098412d822604b20bec14b02f90bc615982f08d0f197434346858cba1a12337c65b0cdd0bb615982ec8ce3196c33846898cba1a2236bc6430dad1c3e3ad870e8e071d6c381472f8f661cba3c0c7b30f611d363d987808d831d3436046d98e9a1b6235ec7a70d791dc63d387708def1e9c37b46e78f4e1b9a3bfc7cd0efd1dde3e687768e6b1f8439a472d8fd61cb212ac7eb04a91df63f5877c8e631fdc39847398fee1ce235dc7d70d7507a63f281e88dbb1f9436e43338fc60cca358c7e30d6112663de84988ef31eec24c441b8f4a106a3a3c7a108351cc63cd841a8e5f1e8c20d472d8f3a106a199c779066509563a3825483d31cc40f441ad8e5e06b235dc72d0359003e35d800e8d731ae400746b18d62003a35ec6bd001d1b06360800ea54719cc26c92cea52b13dc02e836d05dd1d8e02b8762a517017497a528785764aaa931c151254549163339294a48713240ae523580ba4a1a915c117248948a615e92348cff198c33f521782a2485a909c2b92425483e15c922aa3cb13fc91440eb823203aa2d4c6670b511a5633286948d33199434c469b8cca1a6a0ccc1530331065e0a9819686770af419d4127822a049a0bcc15102f105de0a8817682e705440b9417582a205d216dc2b905b50b8615c82e08a8319a42a0467d8cc619f233dc6630cf519e6331867885f70aec17d41f782ae07da1dcc2bf077104d608b81348d03198c340519f8506467216ec2b905b90b6615c82d8a31f0a8c92140b78cca02da876c06323c943ae15c920ea1d3111c8cf50e786ae0b72871c26904c608ca0e6c6ad0b961aaa0e3c1c704b6073217bc2bb07a20bda86fc5032409437629d855c8e87136c3a150db853e463a393c74d0e4d1bae28086eaa1b3119c916479788361e5c1f050bb844a4b0a857c507255141be1e187c58f561e2e3f5878a8f3f00cc036475f8252051a166c2b1059906060a581808dd71a2c31146d789b24be217ec02f00d901ce17e83ff05fa1bac83790af082600bc86d82bb00e642ec02686d7062243743af82fb0a064a2a36bc2bb00e601b436b87a70e4a162c3cf90e70a060bea3cfc07300c6439486c42fd80e60bf417f86eb21c6436c3cf83eb21d642ec31a8225198e4b1c11b479fa0de01cc17e831121ba0bfc37590e3215e436c15d807321761d7c17d85070a1643ac11b8635044a331a3afc07300c64b6486c92db21d10bf683790e30dd642bc86d807321be42ec0178073009a01b436986d90fca1d343af87c505fa43ac31a926319ad0bf6017804d00da0aec28390ed21b2018c17e47978f2e1f843cf526380e60c6c93190dd067a0ac426092d2a1db01cc27592e2a1cb13ac0bf50df87fa0fac66b863521d51bae37590de8ed312fc31892a48dd741bc0288073061613a43b486eb0dae1e9c39290e502fe4362872c2b325de142487246eb80a201cc18586eaa1cb01cc2c8858b21ca43b487392bf8a764abe3458578a517162c87351e780c6479a8e0d1c12549498e03984e7257e) (q (ReplayFast.packedGroup 6 0x4e463c08470a71f028c0e4538d853a1a1c9c5d17b025d4e1e28382f48f0f1e1c1be537d8112150c0e451bba376081a9b4c6890f0e0e029aec26903894d462d8919ca65b117c8af53238b62467a988c6c70ff51d363a687fea2d317ec343515f853645562f88686a28313fc0cb51298e9a1fc2886c33b087143de3f7877f06a143be0e190d38366157285bc5e9046942960c181d8a12f135c0b948bf899e057239fd34f03fe1cfa391c4d327050da6025806685574d0c9984109a21a0aac39190a502121ad485b836909f2425c03686d324164d3c45f916885571c8c852810905561ad49bb9141216e0da427c909726460c14184912922aa4a9c329910d22d24d3c38c823926d11c8e08482ab0d6a4ddc8a0836909f2425c3918305061244a48aa932d254d1c8e1b4872321de443408482ab0d6a4ddc8a0819f21ee429485b9351270d42969ae90968d6b0da41949097225200cc155915f2282429402f90f721a64e2c368857d0d6a4432852d12922be450484b803305fe42dc155937d21de133c9ac90a500fe4e2c36880d905564c44084538b85fe42dc9c35311a62203440eb90f6a6fb44a48af9141212e00cc1b4872305fe42dc0cf938721ee44349a8c6d109ee4d428afc32306d142de85b909686d3425c1b490b7809a434a1b4d15f216e45041b4810905560c7c9bb50b7a12e4d7484b915f06160aac08493870da215f47b190d321ca43dc0eb938904320aac85b930902524df4069538980be47c29c3c06d212d4e16018927b26e54d0e38c92d784720002391d343212e042415587e521ee013c39190ef006201ac368857d25ae4ddc872832322bd4b5e9a190970e4643bc018810905561f9487b804f25ae450408482ab0fca43dc27b935122194e0e27c864f0a514e062328698a6870aac084909705fe4ddc8a0830b2686457a9bbc06121bd4d0e08484f926851c8e08490970e464ddc17f90df22820c2c8af84f909ae14aa9bbc72302124ddc8a0850321be4dfe1fe91eaa5c30f04970537d8b2a03748aa537b809e052c01986b706620e043a3c6c90e8d1c8e15580612282425c391915f06164dda9bcc4e3064a0dc29bbc10905561f9487b84f721a6425c02792df22191c8e08482ab0fca43dc030914121a6004426b817703f2443435a82210e461d04122862f0fd11f9602f87e4a6eb01d40be936b817e4d9e07e86b6a6b71b6400046ed894e1bb2856c6d10afa08840be504383fa056a155d0b7212e443415590f7005e42b402580670da215f40be822121a51e56271936a86ef133410180670e26057a155c2ab22be42b43ca9129221a0ddc877832923c90dde1bb90428f2b0aac8af9097215a012c3ca9169221a425c019810926b61b4c905934f21de135c8f2819f08261fa23cac2ab22be42b43ca819f21de410c155915f0f2a067c9b390ee8f2b04242698794a6db067c0bb53458ca6149a8b5c5a103ed410e84b80310096019c81fc6d32416056a45fd35f22d51e569a287e88333066486d819a8e970c7c90242ab82121414155914100c647ac1fe92048977010c16d42aba12e42b418584e9055644a425d8031005a43bc852937506ae0da225dc4e9212e0c2c856927906da4554192874b0976130c25f90ef26da45a23a5d097061613a4856804b00d61b4492d82f107a249e41b69155064a08e43e192a50c5e45ac242841526ee4432155c4e9212e0c2c15990ad009640fc8218033098201ac93c86d30da208e41b6837306f2475c92d87c322aa0b3492f82f1254a0ea419e93490e621cb420d807522d61e243d48795090a11c41f083a1221a18dc09d83c701c61adc0a6814f117e04ac155874aa6ef425c1e69169216e12fc31b802f0f794dd684b90eb064a455485b836d005e49e29b9c4c302b948a6271804505c1020e0419228a687425c17f8305268614aa9b8c4ad093a178a9b7c02d009601aa9b6c3cd26d7011416f535980da1b4c905815c87cf0f9c1f184388e2f1c5c0af531f86320dc2084c109263d4d262609364a2cf121c1cf504589aa0c9c1b84109a692459c84b904520824d648a0805102124c8c18290a5225200b485b93690da61b44905857d26c643dc02f936b21de056c0fe910ca6d3425c852802d00cd04268b39359228213bc84b8051021244a426a936921ee1fac0bf91550e4a0c9c11c837100d600b48525369821244a49ac9141212e01449a490452082017c9b4936b808a4c729b4d09721de00c403586d32416056c9b3d10d06ef07f485b437180861eca084d16726b24504277909700a24d2481f9043006649e4035837106ee0dac36986d122aa475c905857d24b63d8c9b182f121ee042487784cf02ba4d96166925f07520d443bf87468213017c27f909700a24114820931d033e004c0cd90b70432434c071810902520374067531d833e4c729b1c4f102fd4d668b39349267e4d629a4d0ad269244329b0c6d100cd4d2684b934926bb00bc85b5349a692429484b916700964d6c36986d1241615f492d936121ee13fc9b1914126ba47948b590ef26be4d3c8b45363a6461d8a9b0c4f10f4d4d3e0ff934ea6bf134c3278526a6bb459c19093598b1a45529a4d09722ce012c016807526b61b4437080c106de0dec9ac934922a94d6e0339096a6b3425c025916706f6450438d806300ce43dc36884f126af15f43d353558472) (ReplayFast.packedGroup 6 0x15346925435898e50c692f9425a4e601aa9c1c7e304ba09bc0e49425150e50c426993831ef550c627c843704ba10943408c930b2615340398c8b06ce0e6426a852aa84b1f8c12e826f039210dc08c84250236485426b909706ce097413594348c9f1f8c255825d04de072421b8119084a09ac08d9431284a193c90a84d7212e0d9ca1ac21119164e0c1a58fe68c9f13e40cd825d04d63dec391864f041e32441218c84a84b1f8c0cf9425285b046c08b81d701ad5096255802b1dde509403a94350da61b74048834b1eba0c9ca16543580560da2a16c33d073a122c7bd464f8c5e0864a1686d50e823c2412282011ef6193c7b95431a862067c7ac54318fc6046408d87e51eb248548f282ff1de63e9c8f1c34b23c5509612e826f039210dc212836501c201cc1a48aa88fc71f8c2c38eaaa82f3a440228e868fc709bc132942503b6077c255802b282e50c426485910b0e164c8138edd20a6404c27f933f1ff201449ac83050fc63f62a19c32b256d50c62c38f70a84b12aca0b8587284950be22b9400a85b00ac033804d1e6150ae7ae83051ebd50a606e80cca84f01343e954259ee23b7401592430e3208e47559423886e10b421284330236045c1b4942181ae3c02a0bc4ab04ba09bc0e4843702320454212811b242a0d9c2c38fd91dba3c941a58b731916059c68f80f51a7e102c6a182431f6d50561f582348957097413781c9282a046c08c81510052109421b921506ce12ac1328921282e3b647ea83471042403c48780dd03bd505e12e826f0392109421b811b0232505490a836702a200a40ac84ab04ca505ca1054158956097413781c90232099408d94231242243c0ef81db02a600a415c9415124a037441054159db250547b754238956097413781c9086e0464132842502360d9c15c802902a650860ed890ea83b046c08b80d690d3046408d8868a573164c769491b84de099492a486982ea054425080288957097413781c92572246c2558425086e0d9c43491bf12420374492541b852a0ab2490c119023624844918028924b24941a483451d992496769834b1f9921a6137826503b2243a255c91b04ba09bc0e492b9086e0464212811b0572485401484ab124a5074a10836512422354a1182ff022a21a42a583891da63a740398fed011a506aa10c327034a2352a0ec25d04de072408d8119057200a425192b9086e109416e83650236046415c8029096212ac13782650af60764496c0dd237d246e12e826f03924ae408c842d04ca046c76c8f93283a00a40a884a3095612c47b788d528423f54a118ff5124a509448d82e5283e24b438f920b26e6057481184cd0a4e40ec2bc860d0c9e1a62a12c15104ba09bc0e48437084a50944908365064e0692a12c151034a0c9c1c4900ea847481418e81a4a843097413781c91f2605447b78ed911aa10dc21282c1117e0d9c38889210afa0d1c807941f1fea48240d2541f89ee01740bf541d84ba09bc0e492b91db23e4c15d8ff500ba13dc15c8fd500723a9c1829340a573046408d81530a0a00a415c82bb094212bc95c8ed91faa3fd401c94151ede05d40cf8fb51d4e408c188805109d2130403582390f86146431a8579208e1a2c820541585723f54267803905763fd4753830528354ae6212843705720d9ca0b8923283a5054212843705720d9c491941d1d9a00fc15d8ecf0992141412e854d1dce250c340935f05fe495c73d871900a24ae2a0ec4c905760ae4282825d084a00dc1a58fc90b223f442a68fe712861a049af82ff1d22506e0289358a82f128415c941712460d2c7ae8175033e50662c88fd0a82f3b1c0ba819f282b164476a490f8232046c488890f00511e6e22182890f35504e0c181a8a8234664338540f8e761d4aa06c15502a60762a05c1b503bd502615c82bd06bd501e2e285d70971501622a91550bdb48bc23a45ad8bda16b431e5403894e126c2f15155853645528e8d1d108ed029e26f82df014e049aa00c12f27ff1c1423a508ba23a422c1829132a7fb0c3c1869094a7f7448c8408313224d4fe60c48236a76b196c9da53f7851e19f2041c08308714f5e22593d6a74f096c12b8185274d4fd60c281a0a7e706240d053f1854e078630684670d3107760f0826303b94fbe1d48730a7db060c11b53b5a76a19c29f5c621046936fe9f58dd3048236fa9f5c243047a37da9f4c5e90d314f9e0c193e5a1c6076a9ccc24327314f8e153869aa7c314240cb53df853a118c34453dd8fbe467a8fec0b923f94f6e26e8172a7b3183c34c515f8fea457a8aac45522a94f5e14791d8a37716dc8dd4351865e0d429eac6a527a7173433e53d1831e4a7a9e7c6bd0ef14e8622d93a0a79b0a5c34353a388be4e8a9e5c7f326454f2614085b723394f1e0b081ed04194eee04d93baa78b06bc15381dea787118414e93a2a7831f9411b53bf83d64ef60b0820ca777024c01453b982c206829dbc1eb04214ed639787f08d9b081c3668790a76717a411b53b18a9a0cbc3389129a2520d329d7c32f06994eb60bd8228a3770a048dd919ca7571cec38453118a0a065a31dc5f10d0e4c4431d53a98fea1a221d8c3b101d54e9e06281d8a74b1c0c3c853a38ae21a229d0c5ef0d0d4e7e14185430ce14e760b0939b0ce607129cdc161041d4e662da863ca72f16ac1085395865e0e029c9c05f0051)))) (q (q (ReplayFast.packedGroup 6 0x3b347bbc4db1eed3dce02884e91cce043c93c806b08b21b4c9af91d71d7e0dcc9a44f058b16097413781c30c9e1da42878007005a50dca1d84e900a24e140358f711ef61b4c368823923ae496c3e18fc307a250e41928f5d09820b3428c83bb0c5e4a8c8738f730c623c12a1bc437085a1094219874b286e3dc49c2804b01ba3c02a1ed1f30349489e1e682d88c9f193c2ca8ed28c9f10dc212811b0232193c90a8361000e13743b4802d287a14ec2ae80010da6475c91385951f9a407c9708673202d50f62ca93018b16404a327c7690c9e4c02a1dc437085a10942198f61270a013479e543983563222913c1190236485478c92271e2550de8df831f04de09940ef8abc8ed31da48eac58b1d551dc603a837b1ec91da60038eb9286e3a4473d94350a76046c08b874b1d2e50e475a876923aa035c73e80570ee147563b8805d00ae3a240eb8e7c8ee31e847414769807213043b5877123ae482c3e1925f26e61da419e8e871d5e13748ea54398a024afaa1bc00704de046412e811b242a070c2c58eab0a76136c2b08355286b165474e543385a600a2a0cceb90ce6157a7bbc35500dd3c167728f77270a162c027804b209e3e7ca168f04a497492c28285011f3d492e82785091f2d3f0e02882f09f7f3edc7df92bf1f85417e75a92bf1d71416e82f904b20ae4afc82d505f89b2505c827924b20bd505e26c859d0dae414c7d193838a764a029add001200a1b5c7fe42dd89b60b729a2d2770f414ae60b681c2a54f136c19282dd86aa0b72904c22313510be624a82f88fa3046408d87d09a3f14cc3db492584de099408d811709f213fc0ed80d68fc71344a1a46b58a76149c8fa852a89570ca412e842506aa4a9c24a856305f3195433e4007800e3a9c003825d04de072425587e31faa3b6401582f920460c4435a89250b1640da492d41d03ae350c7c946b5800e097413781c909561f8c7ea802b1db2109421b836705f2408c18884c11dfa012c9b786d30da208e48eb857d24b61f0c9139247201e3e4c2c59037124a14643179047090a1d2c7fa82f107a20e7487386b50f423d12492c4e709d241047fa83eb063e1f5a17ccfd505f20bfc182871b1fe90be67ea82f91ede135c79089250da61b4436a91d70afa1d04970903b1a3e48247fa92e51f26067c27f8173033607e47da9251843209143178528a413135c27e8653064606742968109033e3e4c0388fb49a3f01347a242f9917e1c6411c8d1f20460be47fa8051060a01aa68fc8bf0e3208e4188936f00d6162c77e804f206e50740eb8f9285f322fc38c920d04720be49b792671dfa4cfc80747e3805601147b78ea71e421f8c492cf45123f013403347e38da6482c8218fb48a6f097408a826b16e634fc07a820d1a3d0cce03a8090800f001c19983ab8b263a72199c00704ba09bc0e484ab0fc6399473d802b086e043c2128117070a249416082b1098e0d2c1b3891f17f6121c4968d411cfa115c239807523c61ea404882ff0db61b7c86f87611d2e0b3c90486b107561cc429b83730665249625587e3000e39ec01594171d220524921832521be3a5c1599209125a39f403a8924a413016c74149259cfe1c4435880e31d0512562699344800f1f8c255802b000e12547678503124a3b5425e920927061c64902823905fe0002904c02b0232046c90a92090e97140c3a552099d9a0c44769925126b61d9a492c007092a3b3c90492b8892b001c3f184ab0b223b5427c8925060a3b3424a86551dcd249601585911daa014403586d30da2475c905857d283224940cf92e51d91506676384c9270524960158119023648547668ec1098e497c970892528663b829c1d2571d8d4d7e028811b022e035c0eb920f9d92057627b9340800f1f8c255802b000e0574907805126be164477d941d03ae3e3c27b817f26821c7c182920b1fa2490c0228f6aa6bf0144015859126863f440228f6b24864d569aa8718a6870c148f1520fa41e16447f8520f8a06481417f8319241e24b42c88efaa41f478ca0c4d43809e349e27593409a4b0bfc18993771fe1193e9a1937282bb001c2c985912015001e3f184ab0056193c264815d0e3208e4692920f0992057438c82390e2a1b7c0158d4305fe019c003804b01220d246934d438992057438c82390e2a1b7c9ac936f000e02441a489251df23fb418e93769a4b193c3f184ab24123494264815d0e3208e427c802b1a86483e02880669a87109412e86810992057438c920d005609bc0e48ffd1a86351632a90049a8710dc212849506ce3f241a582cf1a8616c46a24d258992057438c82390e2a1b7c0158d250122001c0334d25899200ac1a48d25241e0bfc193831d26b201447f6520f867a0f349074d279df24ddc7f64d258696132427c89251a4a4d7c7f34d2585fe0c849ac80511f91193e3f184f9095600ac12e826f039210dc08c84250236193c9c181a1242a135c0b383671a4a349c1a589251f4e3e0c02780670da215f40388fe10c8a50d619585269a4f13e412e84251a3e349c8ec935f05fe50dc7868f13009e50d2a1bc11516e603d42048d3e9a4f04545b98d1f1a4e03d469f84090ca6494a693cd1f04ca09ac78786531a86177c11f859d0466349a692c425086e0d9c12e811508661a041e78d251a3e2dcc6a28d3f0b6e03d47944d2586963e9c7ee8f130402) (ReplayFast.packedGroup 6 0x24b47e883050ee250a477d492d9daa001c08c811b09b648541aa892d064a489a496cf1d1ed601440168377205512ae037800704de097413284d10956070c4968e7b1d56425c85d8e972142067c0ed8eb923aa0bfc900c6550a4d47563b8941d1cf94286195852aa12f1f440b1832b0f0a14ba496c26f00de099449681df21420cac84b8c98a1e73b247cb8f870ee23bc285dc1510232046c15d83210052058c29550a180de24b412e826f0956070c00382ff23ca09940ef811b02324854268826b212e14ac27e84fb0fa208cc0b690a1192a08f464b50a19f560c147d35097800e097413784ab038601bc49691e504ca077c0a884d10a86046408a842d04d6046c08b816302c21f44014852710e6228c4a782f90caa193413f89750d3608cc4bd8955053a08f4a08505783b65072829c4d104ba1094295852f094a194c32a867d0ab9412e01680331d9912ae037826f04ca12ac487c92d03bd12ae829800709560cac1c28aa107360454132826b022e243c5f98b6b1a1a344c0238461052a09ec23991e519061ed411881670eb23424683823d05593c0e7fe904b0ec63c0a829c32b000e13442b08563094a3d2a7ddc4ef24f13b9e77386d3241622fc7f34f599d963eac7d38f5900a2133c9ac44ab89a20d542b084a509553dce1cc91be9a8b097413584ff033e14a484b85cd04210d0632487e280df35141a080070a7613442af84f900de0bfc7a5c52705f3097421282f89e0b00c40168ec680df0cac003853b09a201bc2af8f0502a613e412e84250a4e3d2c33e869f0af13d2e2af85bd123a12e2782c4f904ba10b413284250af23c14293869f0cfa191434c4341800e35147bb80371daa3a847e8802d06823dac45f84cf0e3208e4434935926de013c77d942d1f1d21a617f830521be3fc21a0cea109ba0d0443484e50a06141487993411f1d21a629d84dd0abe01bc4348f4b1ee6012ca168efa9ee71374037833d0a76157c7bb8fd1085a099403586d30da2475c92d925f091a132c81586730e963fc47e183d10af215ec34c81830b3a3dcc3144f4b9f1e3c1402790df00d63fc436884f726ad21a60a8825d084a09ac219886902e60064a0384b90cfa4abc2d44d45800e00dc137825d038613741a08d451e963b5408d8119242a3f4426e874b1fe200b47dd902f00a201ac368925b0f423d027ddc74b1fe20144016853b1ee640cc34584850d593dce12e84250c96191c815867d0996157419e94309e97001c27c8f4b0c9a1f8a7a5c4f9000e14ec21682651e521a6432a87e29e5313e42bc4f0584de099408d8117073215ec06781d89a8b00dc003825d04de070c26e83411d4213e426e81510a76099413584330fc60cac326852b23ca3ad4746823323ea482474443418236046490a82ff21be0d0475084f9103b149c3c2c6551d710d0617f8341060a3fc427c8d450a4d0d0617f8fd109f2149c32a8fe6806f001c137811904ba046c1a08785006e1d1c90a81c31eed1d1e17f90df0e2a0c4418587468e2b3a5c1818e90806f001c3c2853b06820bfc137811904ba09ac219811b1dc20ae426d921503863c1473d8e871d3a00dc9b983070e2a3a5c36f850326ee48d473e80e107d60ccc40e833d09720b642b285c30b513c1608d811906823b8490a878505fe0c4c1858ed3214201cc7f6937326ee1c6477c823906d13b86770831106263f32770ce9d061a3a423c2c7850682475418993009cf3247c79f478586820bfc003878523aa0c441858e791d8e3b34767803109b60d5416c87691d820f3475f8ee100960dda73cc26f04ca00b4273876903be162c7b893730e3208e4a114e6f84063212734d43d16ad1e161a091d50236046490a83110b163f623b4c26f04ca046c08b80d724024a1a327c6d300cd0d06003811902361da43278f05242a3dcc01683410f0a139c274805100d61b4c11c91d70f86162c7ec84c1059a1464243862f20a63c9435783c10ce6412a3c2c3410c9e0aec1c2826f085a099408b831f215e481434e850b03b6121c6c58d931b1a303c32e8571053a48c2273c58b1ff10d06327811b02323c1490a83410e8e1da47b9802d000e13743c2874b09ce13942828f870f63013c9a044e7898214ec016857b257e400427387b10da608e48eb87c324be146419e86310aba19cc7fe47b1805a4dbc0358ef7009e075c7c347858e9640123a3c74b1f910d0600387690c9e3c147b9802d0236046490a84e900a201ac368823924b61f0c7e183d106821d1c25f8fdd1fce121432886730d5d1d1e27485190c5e3f9c8738fe10c6a3e9a1a0c7690c9e3c147b9802d09d249e4028806b0da2496c7e1845907a208e43e1857d0da6475c003856909ba0e1426082cd24be14641dd83a9067a0d043c287470f6214ec2ae8e690a0a15e42b0862f0ad20e14137810f04ba10b413284251cde19f473c86990b3a1cc424394170bc61ea48ca847111f539be31790e70ce649947948fbb1e96415c07190ba9cd318bc7d190e70ce63e7c3188f9a8e8f043c1c08e690e8d1e162b4810f0236045c05c80d726820e040eb87851cde1cb27b9c11b0232485400385431d9a00cc2c58edd0e963dcc76784e900a249dc7e14f7380660e143a58f731d9d3c1632783850ed2001c2a1826f04ba070c2c58f051d8e3b74018874b1d9e13a4028806b0da2496c7e18f732547)) (q (ReplayFast.packedGroup 6 0x141469b811f08e622843d4411f806a047c0474d3784de097416581c91a252286282873107aa043410d86010d7614cc2bd486f821e045408b814d029e21bc4b288a1023e115c239812b0c021ea2496c2e301722496032803692430db45604615a80e16a495f867c895712bc25083990ac1087e2c58edc82b7185411a40d78a76087a037c69f0cf901a6137826520ad00de13782650236045c03784ab02b63fb44929013006e076c06b80e11df20dec560403780de056c74e84ab1fda0144490803700e63ebc78c9355208500de0378037095601a427f800709a2067c0cd892d16e31934294492d84ca09ac11a4925924a01bc255815b1d3a3fb40288921125a05747c5492d800e00dc03784ab00d209bc12e892d16e2070a496c53b09a2429c2af892d24b12dc60cf91e508264bda492c06f0956056c7f68e9d006e01a4003826f0232097408d82ff060a0b547e692150385243e27b92788a6f3f24028836b06da3f6477a853b09f215ec0eb815d1f05056e0ad853712420e2448749218232046c78292152095243e29b84ab121e3b3c184806f02b60cf4003803700d2134412e842524f2139427784f709e63b747648ee50a764d7c0a992bf0aba03844209238921f00dc03784ab00d2056c1a3890f067a001c268826f0232097408d858d072a3f647f3853b09f2429c2bc855d03861a7c350815125ee27fc8ff490f8a6e00b4037815b067a00dc2558069000e09bc08c825d023648540e190a70b1a0e4c7b88ff900a249e424693588a6f056c19e803700de12ac034800704de046412e811b1cf60d1c74892150386429c8ea415b800e00dc03784ab00d210dc08c84250236056c29b8e87242a0d848ea84f902a21344487853b0af215741358433071e3ae433992bf0d4216a44f884b8921f429c08d811902a2278c0148eb902c6195497b453782b6475412e826f02b2070c003803700de12ac03484d10a7613e4853855f24b224b4194840d834214aa16ac4d105a9056e003803700de12ac03484d104de046412e811b02b60bfc184830f1f9248540e1858d1ff20b5629d84f91e96157a0adc06f006e12ac034815b1d9e014408c811b05aa3b1c90a904b1d9a01ac36991d724be16342468edd24f20db49af8ebe85ab014400384d104de09740ac8031038601ac36991d726a63b342c68edd0a76429c2af892d241d056e01b806f095601a4003843704de0974212802d081a056448781c302b60d847e490a7269a3f620adc06f081a0974137815903862494255811516e22dcc55489211a6e038416a8d3f0a6e056c78b4b718572056408c811b16e200a45dac15303412dc612e826f02b2070c016806f0956045416982d7154e2dc469d80e102b63c5c07a903f0001056e016811b022e01449a6935900d61234369920b02b6035c9a080f51e1a3c940c191f0924b046408d88d51916235c644943324b110360378037095601a4003843704de09742168425086610340e18f61005a13449a68f710a76429c2af9259125a2ed2206c02d00de001c01b84ab00d210dc08c8425023648541b0840d1e1e067c7c38fab009e01ac36986d10dba15f4199936312493c3e08d811902a204546458ccd16ba23cc014816d1e2e32b407a840919bd1036028843700de109408d8119242a0d840168037095601a40038f0f00d64d3436986dd06661034492c19f02a2046408d9209214e058c0b0802913122734121852513e5103621b806f084a0d840038037095601a42688ccd152203844928cdd071e14a42068ce29e1f00b47bf8f0ea41310dc137842d04ca1094219811b022e076ca104f0f80a200b408d8119242a3e9c0a8811500d6322c5ae88f30da600a48eb816d05923c3c07a8cac9eff01440cf815d1efd2ed6028815d1ea924b615c84f902320974212826b0866046c0a9928100520b4c496852680d33b54750900b1fe248240288309005a10dc08c8115084a046c9138f6b02a248541b0832d1fa22ed469b89cd005205b478e8dcf01ea01a493982c8a44f48240288309005a046c08b934d00d64d6481386d3091a1b741998efb2682035c0eb8f8ea4130144184802d0232046c1a38fd1242a3dac9ac848d071249e2255c06f006e260c80584ab0b1a409a255c06f006e260c750900b1daa046c08c82bb0956054c014802b000e10dc212920906c23f441a3890f1ed6489c3f280e11521489e29d84dd02c61582487c30f121e22fa904c0070a7600dc4c1811b02320aec2558153005201bc137825d09b648540e18f6b0292158478e8ea11daa00ac08a833d05a60b5c9bb80e11df62ab4528881f009601d419980ef262d48162de85a8a3e73a748eac58d1d554726035927f26c542ee7c5830f1f05428602789d726c5425e809830f1fb112ae4c184aa925b16f42d486490cf9243e8e4926689570b8c037803704de046412e811b1daa3a848058f8f005a013c2c6902709563f4490a81c31ed6069454380e11a4a4d6424693408957013c0168347061e01ac36986d123ae15f492f848d02fd01be48784ab00de09bc08c825d04ca046c18f876903be24b490a81c3287a320a496c03709563a84487806f063e1da476a8efb204e3c747e8892d23e63e3a496c2b100ea012c016814b26c61c7c35b80e31e81243e01b84ab00de09bc1328ff1121e00dc2558ea100de409c76a811b022e) (q (ReplayFast.packedGroup 6 0x3c3682287b309c60692644cf0d26c10dde05c83690256403c137825d04ca076454480df0392320a1b4c3570de23f5478c80490256403c0318ff51d4e0c2c811904509aa13fc96c8ed91e4240ec016852b033e0ddc7b743579e3204ac807826f04ba045c753836900be018c77e8ff51e8a0d5c06f81c91db200b49b780750da632240c28c0f056601240c481851e1e255c35b4f0f81fa35da1abcf1906d2018c7fa82b31e8a017c77e8ea70de23f54024812b201e045c1ab8ed9005a4dbc03a8a7510622a3c36981890d6e03f457143699d4e1bc47ea8f190256403c7878efd01ba01841ab8f451db200b41b44f0f9e8a3e4c7538f19009204ac8078fb501be3c3a7dacea70de23f5478c80490256403c1ab8f0f9db200b49b780751e1d1bc6160812b201e10dc212848707460e7406f836686d33e4c7538ff500921bc47da417d84420da493f817c86af010c1ab9296a08309bc12e8115023602bc059804103893c66003812b201e037c9a34b71860a0bba095cf191dfa3a9c0258b711ede00c4853806b0da61b447da920b24b64d3c81d812b1fea0db493c876305da13cc81b83d120824bb4823412b96e23dbc75380311e323bf402590a700d61b442be812b1db209bc82b80430572099482f8f9303b206849238c99063a408a853cf191dfa012c5b88f6f006204ac76c905700860bfc189902309aa0b7c79083cd06ee40ea82fc1190236054c0318028a0af2dc47b78fd5099e3a9c1878f2105563ed281fc4cf007e3d3693d92569e332dc40958ed9070a09bc12e81c501b210dc08a8425023602cc056804306bd2dc60958ed90232046c0a8804116e23e4c78c8f4d242a00a47ea82bb1fea017427b8ea700664d027a6cea716e23e4c7a68ff509ee012478c92e300013dfe06c80d29e9b012478c8b711f263a9c7a28f7f1faa00cc7a6806a9eff018478c8b711efe16548114f7f9e8a3e4c137826504d60c740ec8fb5046208846bb4f1996e23e4c78c80491d4e3d14790802f123e3d368568fb49e3304ac76c804102a2046408d92151e3200a25b8cb711d4d3c6615d8fd506023fd25b8cb710232046c184830f1fea3f54031921496e33c64024805f00c63bf47538ff506da3d347bf84ff09ae3bf47538ff506da4a345b890409eff3fd481184e91d4e0db493c802f1e413d360cf902309d249d278cc12b1db201040a883850232046c90a802905763fd478c8efd06da273c7a6819f06593d3608d811902a204ac76c804100520aec7fa8efd06da23d278cc12b1db2046c0208385084a10dc08c921506be0d0606c9296825702240958efd1e323a9c0958efd070a0224003804f02f601841a04f199f26017c01b412b9d4e02e41c2808904de097478c803703920384031812b1fe93c660448f19070a10dc212836506120c4c1878ff520463f5426a933d0022001a78cc07500963e4c7a2802d26de3c3e78686d08fef13c41b787f69e1b052c370857d02fe05f405f849301fa1ac2772c40f07f20bd273dc463025d34961848d249cdf404c9b18f8a9ccb42847c34d3f850619c269dc1070bf63d3269bd1810559248630a836f06da3fe2437c0632675185621b842d084a10cc77c8f0106d63bda1d5c30926990d067c98f451fea3ed480784f706124b7a08fc037023e39f402f8e891d063a34110834104ba09bc0e4826b04ca08c455280dd07563a9a1a0c86f006e047c73e806100be09bc13286151d56076c2c689211d3a3ae427d83408c2b21bc01b811f0c2a39f2496d2bf2471185629d84f909a23a0c02f8e8904ca09ac7468231044215ec0628a8d034218540b08e8300be3a24746822104d609941188115022e03142bc8acf04863ae457786a3028d1856010801f0a7612e4008825d084a09ac219855f0c2a05e235ac4d1003e0084135843309f21ad2437c037023e39f44378ea092433a0c7448e97085a099413584331d6a08ec1f688a187b6089c6bf486f822a045c2ca8e9d1d7221bc062848b028d21be08b871581ba034a08fc037023e3a5c0318265017209bc0ec87151d063a24132826b1d1a08c41108c968fc31f8407d4715806e047c74b806304ca02e413781d904ba1c5427e886f03923a9c55080e10642161c7558eb90af61274900486f823e3a5c38a84fd006e018c13280b904de07644378321059647ca437c71509a2047c74b84fd103920f628182ca8e2b00dc08f8e9700c606a2248d4351d4104ae1b68aaa823f04ac08f8037125a061473d87151d2200e42484715806e0044137825d04d64a9c19292d9039239fc75793151d0e08547374491806e39ec4968e83023e061413780b904ca077c0958049107a064c00f801100421c541cc84908e2b3a44243839d05fe0cac8f18ea11d4e14ec38a87110eba4dcc74384dd0aba05dc73f940725c23aba38ad25b0f42417a248ce91006e39ec171892d1d06012443782b300ea0cf445083330db61ac4248814924be1c5474348a18ec21b7c048486f81c639fa38ad1e50e2a3a8241ec4870dc7045408b8146825700dc496811f031e3a0c1598e7b00ea02e402481171d3a03841b68a79107a2b9c06080fd0dc61adc01a8e7e823f02e408f8e9d01c2248208fc385006e24b474182b31cf601d47328049021e121c7468e7f01c600d443786b1001e1adc35c86db255a1b8c06080bf06f20dcc1bd812b1d56) (ReplayFast.packedGroup 6 0x46c08b8051009e012c7c38ef703ae033236ec0410086022436e86d300011b76080920b0dba3c4c7ae84c302be158410184d91fb91b768eb8101021e3c5c9708ffd09b21582087c4c10562043c02884e900d649e4368925b05e2327432f86611cda05243db44e78f3a4974177437982ba1b7427380890202043c02884e924f201ac36986d123ae482c92d82f10b1639cc6928c9d0f3a0de264ec4590982165464e925e9a4b39cc22c8089021e010c0208fd91ee213049a98595193b0cbc9b24925838201ca38ec35906ba3f3236ec101005600cc018858b06f10bce21b8115085a1094219811b1ec20bcc7e44379822a046c7ec82f31ee10dde08a811b1dea0bcc777437381b646fa179c35d043f070405a415d806e0dcc02f815d191200dc1b9805f02ba0404179837706f21b74016821e8dbb00dc0248d2686f300dc0248ed51f1e409c01691c886ef00dc0088f0f06ee3c647f8437786160de20aec2f3006e0044080837702ba3c3c78683791fe105761b9803700be0bcc024815d0e3a3b3c36e8f868e3b00dc02482f306e6017c0ae84e90e3a3b1476492df1d951c76016806b0da215f492d871d21ca3cca38ec7a121ca15a4080924b1f3e4afc7d1415d82ba3fc21bbc2f306e60ddc01b805f009224947f88f870e3a4392492c037009224940aeced51f1e00b40ae4925806e01242ca8ed31f161b760168d2686ef3494805830b1fd90dce179837706e61b747f847a5885a099413584330b5219cc34c46dd9dee3b3c080837926de1b442be92471f0e1b4c36e802d00ea137401b801f00220084135843309ce14ec28292810af615e40c2817701220cf42ae87a520091dc6547818515790de61898fed05fe0c4464e8fc886e70ddc1798037009200443b8830b09d224941b9802d00d649e436986d10472475c36e925b0f8634ec1bc858b1dfd0de677685690b2a0de269dc0370202137400f8011004209ac219807506da0dec1bc8f470a761414940857b0af206140bb8091067a15747a887a5a80e1a2c2d443798092007c3d083791a7605ec92584e902023f34809901b0a761e9480b92e71f5d34ee0bd924b002204049538fd91fc24afc7f3437982f6492c27481010042130492f82cd067a0eec7df924b02024b9c82d437389d20c2c080810f1cce3afc00086d30da2475c92d82ef05e20dcc1bc836d1da64a9c82593491d991ee6260925e8ee33d0477d8ed5006e0ddc17980650202004478c8771204e141402484dd003e00843dc48e7830a15ea3dcc1010a7601d4016825d084a01ac36986d10dba496c04887a1067a40bc496855c86ef0bcc01b8049020209bc132811725063c14787806b0da61b44905925b1a760acc3dc81d9031e077c0c283771ed63b5477d8f4102924d6403a86b7091a2f6407f82f086ef0acc01b80491e0a01ac36886e124b64a0c27482f106ee3bbc7638f3100ea02fc07f810711ce1ac21bbc0370092130c2748101021e4e142ca8e671d7e0ddc9518ed29a773fc43ce8f5e8f7300dc69d81a5031a0124782810105e63c3c03586d124b63d143dc8efd270a087a7a2c037034a06340248f0502020bcc787806b0da2496c369920b003e3dac76a8efb1e8222fc9ac87710f423f442669027205e3c86974902a9e1f4a0c01b80111e1e0c2c78ccf0d0612402a787cff106260c447f68fc91eee139a786c30b060a4a9c7e84efd9dde1d8c7b84ea786f649e2738c62107d90bce01b806305e60694132806104de076469dd28319050bce01b806303520bca644cf8f0b163e5a18cc31919391ee6165810085e700dc008810109ba05d40bb826500c209bc03181d9022a10b413581170f7232245448bdb16ae03842308e711dfa32942a88ea705e6141c64f823b0d3a325c69d8ca69dfb0e1408a8b5705063b642438ca09db347a43384ea7803e0084080825d084a12e42ae85c50cfa122c18f839c9ce3156c1cd8ca519420a0c8b991cd0ce132761aa90ea9913099401b806104de018c0ec883d02011ee6132803700c209bc03181d919391ece137826500be077c0cb46f180821bc21ecc3d90f711c5ea158e868de313740e0817486d30d6494b43578232046c25784b1005104ae280857a82033a9c1b48fd502023dbc1ab82ff02563fd4028903e825704ac807831f06ad040608080110082001a080c3570256403c080832b2045040675383570256403c080831f1fe9040602884e906d23f5401984c106ae0bfc378810126de49e4368823906f6496c3e190371f8614641e8862f208e3d1487387a102110406044835706d201442748fd500660ac417f812b1ce2043c77e806b24f200dc36986d100be15f492d8f451f263f0c2c592b107aa1164080937a8de301441b48fd500660d5c17f812b201e045408d8ed90de23bf406d80af1ee60cf402f925f1f264c3c3ae46f186d23f541ab82ff025639c4087837780a200cc03592790da61b441bc837323ae496c9b28fc286d304ac807832506af04ac8078f1900221bc47ea835706d23bf40308ff51d4e3d141859023208a135496c8ed905be3c8481d8377005a0eec0718f6f099a080c38b436986d23d121bbd04504de097413581c90422498a1b4c6f11faa3c64008812b201e0da47538031005a3dbc76c84e30f650da61bb83691f261bc47ea8f1900920044095900f1d4e3c3476c80751911))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c0008101092a14dc36e806b0da2496c177861512421d8c80942ef80a20bbc03546dd822e017c3d34537833e1bc224ac26f04ca045c0ed8f7f092a0b8c93c861512421e747c542ed832e040400084d10a7613e4176855d0abe0cf41ac835d038214dc080835d06b21dc229bc05100e63d7403586d30da2475c2be925f091a49e41b6857b1dde075c9728f5485db000427c81010a76065c028801709a209bc08a8265023619dc03586d323ae15ec3b481d925021c5405a8d45067a0d64176935324be3bbc039848d0db90bb615c805100d61b4492d810105c63f3429b927905da273c47a84f307a214947f086eb1fcd1c560808017032e1c540e0855b01be0ae400087711dde01cc1b689e31ef60e5424489fe8ee3014403586d324160b8c0809257207e12347e6853724f11da6080801701b21c5608a811b015e156c056471380424a2233bc4f90a7612cc25a87d289df14ec12e84250f49065e01b81010002005c0cb82f900be13e429d805100d61b4492d857d0af24b9479987a11f3e1a2c7d142f989f214ec137826524aa00dc00f84d109f2008429d84b904d610cc17c92f709de16a42e085bd26da4a0c2af44ef803e134427c80210a7619da193c07526d50be627c853b11ce00da0cbc2f900a201ac36a87410da2496c2be801702020004268826f04ca0c9c0ef871509fe1c4c24684ef1dba4d6477e819f26da065c0fc92511f6d1c4e21b842d084a10cc93c87131e020db419590128e270dac1bd832b1df10c9e028806b0da215f401b805f064e1c4c1b5936306563e2a389c05100d61b4401b805f0ed1125627784f71f2d0be6028806b0da215f401b800102021ad417c849500be39bc38987698afa3e5c7a384f700b23eda24ac03701c21dc438a42f98202000401b86b500a201ac368857d002e027417c871509fe014403586d124b6479477e86d324160b8c7ac934f092a3c0a38ac2e325ca43ca17cc03704de099408b805f05f10c9e487927909de3e5a17cc1db0e290b76243839c813b0c9c16e40698382068200bc011006e0104021802b0002040404e801700d20be43b487e300a22494496898300da21a4368925b1df9260e7ec93391de924b60158f2526723baa492cfb726723bca434d27b0afd1f8e7e48f171ebe0aac7d547a781b24a42177c6d30da2482c92d82ef091a13bc92b8f708ed3004408780368e270dac7dd42f989fe004401b804305fe1d2c3f1835905f2158c04d916680d3000400b84ff002200dc00c810109a214ec3899280802f1da404e8011006e005c00c8101000213444348011006e010c7c18f87060a00ac7cb806909de3a9c778476982f602740088037002e0064080800109a21da43b287a710d314ec27c84b90e271c4c29d801700321f4e12e84250af21e9649687a48f4f05ec015801100d21e7477b8ef90fd63bfa3cec04f02f601ac368857d24b64d8c73792951ff11d96008803700820d6419587648ed3004401b804100860bfc3a583590ecb0684829474b8e960c141878fec8e973f241848fcc8e8f4d8c0bf84f5209d1c4e2ae80a90abd0aae26782aa8aff133c998415d80221c6a04ec0010022260a000c10104de0454132815d00020bfc3a1809d06160c4c1888ee10e3a3f242bf8011005601043a38f131eba3f643b481df09863bd40258e6900ce428436986d11f06482c7b187d721da057c1e8821901da043479c457f8576040408a811b20be02d47c181c109d63d743d380310afe1e7204ec00102ba040417f87431fa20c3c805809d06e7037c1b4409d860a3fc401982ff04de099400888691e3a409c3b48efb03be012c03390a10da23e3c7b187d721da0f4410c87d31e810006000809d1f1e013c0ae810106e63dac0d486f0899b05fc19e92ca86f305440208028813b00040ae809d1fa2133415d905f00820de47b544cd813a3f440198101022a046c7f88051099a3dac0e08041016a02b419e835900d6402c36991d724be03642468efb0dbb0db493c44cd813a3f441bccf1d099e0aac7d84373813a40fc7e8409d8202046408a811b0572136c021835d05c202d40e08f6b006202747c7815320be00a47f8804900be01ac77d8f410da61b44905925b24ae1d8c3d084cd204e40bc9258f20813b00c4027806b0da6482c92b84cd079a40aa000c15d0202045408d809d0b2a00040158033006200bc38e8f13016a249426d931e80030274080826f04ca00041b9804900c2076441e86dc86e700042ca809d02ba04041bc83731a863e2a1b9c26f04ca20f41b981d886f300042ca815d06f2012c36ec06b0da215f48728c888003027415d905f02ba0104031859500021b4c90586dd0e961e7403946dd80c60aec82f804104de099436e81df035621ba36ec0b906f3162c21b842d084a10cc78083732025043e06c8117252102760ae8379013a00ac0198031005e1654080811502361c7405a81c11e1102762ca809d02021b74028806b0da6475c087833d0f721c72087c05100d61b4c90591d70202022408a811b016a07043ce810f00e64a9c7ae46dd8202045408d8fed06b20da406d80b51dee07040258f5f00d61c4c3ce40cd8096033406c8ef6813b040429d8011193a1b7419e809d0eca475c3dc85950e39327602080430022022421b842d084a10cc04d876523ae482c3ce8f61021e3d723b2c765019b) (ReplayFast.packedGroup 6 0x10c1ae8029016a012402f81c11cfa39fc743836d0076139a001c001002e0ca4195810100ce000c29d84f9123613e4080853b00020ca4748811f05fe045408d80db013a070402080d90159036e08f84d10ca614a40d081c12831019e000801706523a441958e9d1d2e047c17f81010a6e1e14033809d23aa167475c86eb07e21b5a04ece8d1d0e00fc757934f0e3248349708e7e80cf0acc0008eb509e600041948e910202047c29b8e87007e133c27f815305fe1344746878500ce3ae433980690ece1b0c2bf8e7e80d300fc2679353059a0cf41dd92cc80cf3a3475a8e87029209741358433041e3abc2d486330b3607fc9a7899b0e22347c25c401782021344000801709fe207200bc10109a201a400b80110092000408081150236047c7558e890e864d8c74880030e3e0d6490580b503823a1c00fc03f099e495a00bc001020200dc3a180170eca000a00bc101006e1d0c268800106ae1f447a5855d06b2000e74b8e9d1d563a4474483010fd500060808017003e000c00080db09fe0bfc26891e50a56149c7a58655021e012402f8185032e3c149418aa101c2027438b8ee700cd065e17f87430e9605f61ac82dc821f0bfc01b83570aba1d0c1ac874a81b70404000801f05fe134406d806989f21ad416a852b00d200da06dc101002e007c00180db05fe043c3a58743006e01240cb8725047205f4016802f1d81065e9b18e6f06123e1a0bece790612247c79e410f803e000c0808001002e027406d821f021e0c14732410fa1423e0a06dcff9060a0c247ec92a72025000e00f82ff002e0004080826f04ca0aec27e905f000600dc024806103b20c7406d80e105ea10b4560810f10462094132826b07d61a7411d8acd15761d1c38f87210dca05f421b842d084a10cc76e8f011e8e00b4193417d8ae22b02087cf8b1de20dbc7cb40db8576005c82f8101000213f400f82ff09a2149c06d86551f45036e000801f0576005c82f8003006e0184080826504de076418e821f09a213f417f8527006e012432689d70e8d000e00f82ff0002000c024871a8007000c025c061021d000e08082bb002e417c000826f04ca076418e82bb002e417c00f82ff02021d0c000804b0202000c019821f1f063f3477a87f71fb1012e15d801720be099413781d9003e0bfc080874304d6012c85d9097215e08ec1bb830f1dea3ce47f0836f019b089c6bd404b8202005c1b9401f802e0404000826f0232099408d80cd043e007c15d905f06424cfc0ec883d12b200a4024837304ca09bc0ec895712b609ac03586d30da215f4370804b26c63b247788f33064e08c46bb404b886e10b421284331dba3e5c78093751e8d007e0808001002e033410f809d032e13447e4804b006e008400f804900d61b4c36891d70afa036c02f8f8726c63fe429d84f90af212e427784cd0ab9036e2168197084a10dc21981010002005c066809d1f92012c767821f006e012403586d3241622fc7b086d50e821b442be84d105f23fe49b18f8709fe067c9b687b30a5207e410c862f048a3eaa025c101022a046c1ac836901b602d477b81c1009640fc7af40cd832e0bbc7f682ed05de065c080800102fa0b2429b8f5f09fe054c268853b019a3f2415c835d097219dc2ae40cda07e012406642c9832e0bbc0be80170202045408d8f87009e0d040ac81c105e602d40198fab067a01ac36986d123ae15f4164925f00e20eec265935a86830bbc0cb8f87009e05f400b810100023d7c018806b0da215f49b18ff90a7613e481f8fc906ba0d0448d42ef82fa123408782bb002e417c177804f00963bc2177c2650576005c82f826f03b2046c08c848d005205441ab817d000204043a484fd0af60bba246c17d000204043a482bb002e417c137811504ca046c024806103b20c7417781c1016a0cf4278803300d61b4c36891d70afa0b2492f84950776123497a817f1f4513c679c8f831fb23e9c27892de892b00cc92f848d099605fc7cd431d89fa0b2a177c2ef0b1a3f34737803325650bbe7b8903f1fb105f60be8017032e00dc24a831d0092007c010810100021344767802d00d61b442be861500be3e1c9b18ff90a7613e4177461584de099407082f91242077c560417d802e065c01b8495063a0124010810100021344137826520be018499e81d901c2412c03586d30c2a3b247628ebf02fa3b2a30ac26b04ca08c408b86151f063ccc77882b1068e01d441b8a7726ce2b9230ac7150c2a1b7479c47159f4e1b761a38abe8c2b0994135822102fa08c477a834715c9125602480211fda3b4c82f8061005a3e2c1bbcf3f1df205f47d7431d806e008400b826f04ca0c741bb905f00c207640708abc86ef00dc0cb800102021ad4176431da4b200dc0248197002e0004080831d1d9e00b403586d10afa0bb427c82f900be3e1c79e9005257e487c80042ed8b1a3fe20cbc197005a00bc76081010002005c0cb821f006200cc00184d105da01cc7ae82b906ba4a5c06c837700aa0db47b28f551ee2054c27f853b05df15e42ae84ef09710bb60808001002e065c01981150236070429b80b5015a0d7438e8f8300aa036477a421f806200cc08a811b013a412c7ae8359043d065e02880170002040408a811b032e0bb4177809d06b20da406d80b5038201ac368925b1dfa40fc77a87631fb10bbe176819700a2)) (q (ReplayFast.packedGroup 6 0x1e727b8c7f508193dbe9d18d469ed7183c11a4f65a316467a7b0c62126953d7e28486249ebb07ac38b4f59a46e01b27aac16104253d4623591929e2f13e478b4f4ba32e0ab21a0c5f5075211741a04f4788be4da27a2c269041207127a0c66305da02dc23585011da93cfe14281c1024d3b2e76581c49e7b05847658161050a087c1064f01850a05b47804f39895212bc2bc4f33850a175c2ab867a9e630a0c09046b98766181c2e08d3a8d6b1ad435c4f25850a256a762c29d08c63b149ef4f218606420a782c29d1e093a9e1418ea69e3b07ac1184eab85063aaa78cc7e70fea0da278bc4fb0d393c4e13481c29e1f13ec3124f0d8506048438193ca87730ee421c4f0988ba0a741b481071d893a861418ea09e0b06bc0ec91b9017215a473d917b27bd2dc61538b709e07183c1764f01814a070a77fc445024d3bf62f4823a86930d243384ef383d63a5c86d86671de525664ac919e8f7711ac15487ba9df709f48ce4ef98c421a7277bd3a318bd3bd613d8b7a9de707ac86d829f0cd21d9221bc4370a811d8e142876304193bc60b081c696e315dc2ba8b709ddf1a7c30785e70cf93bb62e88eeb82d2084a773c5170c813b861bd89fe839f0a7c08b82d504ea073c06d4edd85124e7276ad19324713b4e0b3820c9d9f0a9c2bb81db1d9b14244114ecb8ce6084a764c18305a93b1e3eb88009d8b45ec0964ec1a16e103275fc2a524553ae60f683b09d6b055c6444e91852e3a42757d3df23fa39ea755c671236219da753d1830dfa19dc33880890a864c9a750d1830dfa0a141bc86770ce209a49be4e9d8cd206cc13a4e97850a05bc2e8820e9d231f9c3f98e8d86ae1f5a744c5ab0425256e055895a9d0f05bc2e882129d0704640f6918c9cf30a0c73c81209aef032c6bb4e7f82da084a73ed0f5219e08848844e79a362467a737ce6f19f504960b781ca8107049405580829ce717741084e6f84823312736c26903b539a614a8c189ccf14ec0e247bb8f76017c06d4e6584d2096c137892c9b1709a412d820e9aef03240144d4584d2096c1084d43819606140f14d3b83de16a21ecc3d90c2924d649a89390971349e0f785c124650d961b3832506c9349623089fe9a3f07041094c9d8c1a4362644c1ed00512dc6142918d234607bc25c4983a2fe04ba4adc449024d0856378821492b316ac10a47f78c3e1fda496d1a325f609d2492c1e504d208a40bd81e292430a541498c3c9237017c0cd48f583de09d2473c49f093618a245fc763042920f613a91a3036612e2170c04305c120de176812b016d208e23582a90d3920762bb84b88fef186425c47e383660cd23f0c29323311f5e3ac82ac8fa7117409747d1852a04ba3d9c28b015607223d2c57506691e8614580ab23411e7615082748f0b041c22e812c8ee31534338476982d206aa3b2c4b90c260644119476384d2072a309c6090c2612e23a5c1eb26191d260b081aa8e8f06bc0e2463b853618ea390c65d2461012e328804a8e3b0c1c8e040a789be029a38dc05116e11c5e15193ea8e2b0e1c1a846eb805e247a372c46327191b7614382108daf0a149cd46bb8076410a0f4c14f03d106b60a681ac8d67053435946b5829a1aea206c46308190da614d836885930a2416446778506048a30ac03d25c1016e02d87a08c07011498a457f88964fda29bc0630fad13c6022926289cf4f0c9179172899b0a9c2bb8187237112561ca8476892343ac3a181c2891b122c1d2440d853a1a1a1bcd183272e467a1bbc2890bb208421b9c183253d0da622d916886b711941518698814f0b6422480a686af118c8bf87f5025a0894343435588aa11d21a9c45108e90d0691d812c864f098c12b81c4864711ac154869d2782036a190c075006a1f8218ec29b23550be623a82f3a45e1a1a177c29f21490bb623582a90d310b7691f847685ab0a8411842c98b9a19ea10fc26904b205840e2419783b6077c03f939282ff0a149ae820e82fb0a140b0935d2735057613e93508293156c33f411f8c16180a087c62b2041036e15492b4819b0d4c1ad8438813b13649c140698062130c3de40678232046c1bc40558a0615e2025c67300571214353401f8b9619f200bc3550ab9000e051855c8003000c0008017063e0c8c24840178002047c08081150236005c750801f1d0e01040e080b505aa0d648f9401f8002007c08f80d900020404001801f002e3a840158e9d1d06047c15d826f04ca09ac73e804b05aa3aac0ef836f0e3642bc0318eb504760334744404b9d06014c08087431d2200fc26782bb0136495c82f87111d1215f40bf936309ea3aac75a86b50339007e0258001023e04043a18003003e3a840be8ee0803f047c15d84d109fa057482f801f0819012e000811f0006040400b8ea10096057473e811f02fa3a7415d826f0232099408d905f03b2256401486b51d560dbc6c540178002040408f817d2869000e0008101002e047c0be8001286a000c0008ea0803f045408d81c10159005e17f80030002040408f8e971d42007c1968e9d002e010c1ae8e89252e0154033401f89d2000408f82ff064a3a4400f80010057037c08f401f898204041b4802b008239fc743801f26421c6490583c1241a1f04757851909b218bc75c867300d1019e06c8e7c802f3a8474b84e902a60bfc0808119022a046c1968e9d0572) (q (ReplayFast.packedGroup 6 0x4ea423a542983d6084412b8234a847274c4d489e11e1222c2a10c41307fe0bea7a5cf4b0245507644288950b622242a0cc3cd0421505e22a84571509504637e867701120a140e4826906f149861bc867704d245e2839c29524c11c16382847686bb142c25c42e186ba0b8216dd071060641ca021c04305b5503e1448680a7234e443ff42f385e611da9d4d3a90f514fde22a93cc802b008c00a80b0a75705449d553eb88961a029ecc2970e414f2e1438efe8b8f07bc2e3479d822e1e729e0c089275b09ec09153ab82aa07129cec54300014df61da937ca7371bd408542d9a1d60b6426f8212a727134c26b820e808701140214f45850a3d127c3c289280e1a0217cc45505f10ee61dc8f86a71b111c1af43b983da09b40f783b8976b05445da538b82ce011a9c2c1eb054608c29bec1ed01d5171e2e39244907b0a1441e537b8f160f0a9bac4d90bb9136e26d82d885c3136c170537397da09045ef536f85461864944536d82ba2a729b5c27b04fa2dfa9b4c10726cd1c16382812ca6cf115c9ff812ca6cb1fdc34e52f38cca07ac9794043850a010c45f417f82de134c0bf536189ba084a02fc05f1e3932268d18c8904e94d7e253849b0bb94d760ae827d23314d6e22b812ea6b3115c14a935788ee1c140975353852608a29a6cd37025d4d265fb824118094d1e22b8295280139ce108859d1eee39ca9a0c78108f14cfe1498ae8a67b11441ee533b896612a43144eaf8fea45fc0d7829f1d5d493e28e924ea5e3415c9788784a67312cc25085e2a35f110c8d75331852e0a5463d53218886490433e529d85061bf48c186770ce2022494e50238b6a408a8d4d1a90ce14a8e0c782368caf134426c8656a37b13448de4ddd9bba4a8c6f24ddd8b663772434c03310d1438e0c190e305dd4c7e662823d1969492e9258de4a62f08f46f251ab85520454332828f23463e4a009c01323554c562ab85c90cf54c3e23393e2a61b059c0d053078b4a07da980c1e704570a6411552fb8222044c5a652f78ba60842857c107215d256e145895a8f67150c3d950a1853e42826eec5b11bb94bd60c88236a5db079c811420784f2081a974cd6f047a3602972c27d0ce1168e28385a2a5c717a431e52e19aba15346a04149851a052296fc1e70526412ca078228a5bb102c35752cd851a16f433e52cb851a09d295fc1c30a764ad626e855ca04709fc8119056a56717d431e4085810a0cea958c5510aae1fda7a0c2a90cca045c8d18f4123b10076011801d01a14abe307869ca41f483c93b4f418aa23d02951c5b51ca14a762a181c6815302a40e15297a08e1d4294ac5a7076a07da946c28d0ab6406c874521fa03619ea90ad215243e371a90ad21f24294a260f98232a507060c93fc29f1e0949ee0f38204a4f31e1472c527783063eee14f91b88b530a5c7dd43b7876e16a293ac2e52201499e33381f504e949960b181a0a4c7008c00a80aea4bb45fc3fa8eaea4ab116c22f8e40a4a309e4918524f831606a2925c23d1c2546c682b91b12791491e14187f910021f5e81787d6803f110c00f5237a46e36da811c0f5204548ee0b180a9038d48de2b88da2a46b07c411a5231852e48be12182aca44f1d3c3fa93a0a43f08f41208de2a42b090c708520f8d164fb28f8d17f0fea39ec9ef80b923e148268f1811ea3fb0bfc1d151e3888e478a8f9c45d1cb547c62b481e2a3c715542e486789df30a8c77c51d5888e19fc33e854f0aaa4c1a8e4c463053a45fc3fa812d274210342f8810ca38b03d42da8206a38313f425c51bfa0ae352a8ddc259046946be2e586789e071a7c78151ab802203428d2c2a1245546060c191a483a3060c17781dd04d207428bdc5250351457e8af82eea2d330ac11e8c3ca2cf076c8afc26906e543ce11e8e14a05f0a0c81750e583e20dca86cc0b905dd42ee2f493aca15f0a6c2fd929d06d10c8e3078322a15b063c0ec50a783e209d2852c1f1076142868bf87f51d8209a4757509781aa443a82fc4d30a52129c2ef505b89ae071a2e7c54306c516fe2e785bf10393e6e7cd919aa0af09fc07a8120a0a703d48dd504f8ea2412e14982aca08f0a0c37e9183208d3abe14e8eae8f0b0a643c250478cee46bc33850458b664442821c29b274540ee37e8120a06f011498c502f8dfa460c0908201233d08ae083845d04564eac096502b89a6177a813c08906c5408e8e28206a03707240e28041265d405e2e69000a02701041064f719ee21d3a807c297274520762ba881ca01714142bc500185120842099c133232635da7fec29b06ae1bea7fcc463053a04b27fac2890bb2110c3404ff1853a0d5a73dc29d1cf53fb622083671fc310bc1e74fd99d821d3a7eac4d709a6084a7e8c569017207727e6c4ad094a18a27e4c17104253efe28486289f773b1c34441d18d1607427dbc15502a6076a7dad3df053a118c9c54fb183be076c02f92908ecb07ac2e885c10ec93ebe33492dc83a307441194fab8ae22f1a7d3c5711a8d3e8e0f58ec89f3f07ac1b94f9b8fce117c8af48f58cce23d27cbc041042501be14485cd00dd3e4e225811527ae3d0429d80b69f1f173434f857e8a63167429885dc9f170a1c7694f8784223ddc92785dc9f070a840ad49ed93da27c40144f7fa3064d42760c7f51d813dee15193d89eef083427082109ee717a41f6479d83d6) (ReplayFast.packedGroup 6 0x16c17182ff0cca12f41138fcf009751547eb804b1fd5089e3ca83cd1ffd052e02d8e9528be140c75682ff05ee3a942c48e9f002e180c271827104be0c641b881c880b7016c188815102960d7474586670cd20aec25c85030856108c21a82730b463adc00b826704da3a1411d822709d709c413381db192d052e02d831105fe138426e84c10562099c13693290092018c7428e8b1d523acc27585811d5a14d40a58eb7046201aa0a5c14b0b36089c24c87270301016e17b805b1d490bde0a884d72381016e17f8fb3002e199c13386630cca09b47a1805b1f2208c41108ccb00d640c427a82f70ada18bc31985ef205a330c27083f50bb915b633180171992331c3a2840b03f2330499785b7205901ae33386650a0e18b202dcf69282a14da00bc56d00d60bfc963806b002e15b40cf8e9b1fe60c4c1888fef00b63f2a035c56d033e005c0358ff30f7a516279bc04d0f3d01ae0a8856d06ba137428586690cca3ee42b6819f1e6e3e5428582bb00663d0c026806b0da6475ca328f1e9f7316442c5857920713e567ca80170ada067c0a88fcb1fa60d7426e85911fad3e5600b856d033e19a433381510572138c940835d1ff6162c7f943d9a05a3f4c8188f1f0b360f621aec6690cce0aec1ae4017802e3cde2b6819f1d4a19a4332858b20163ab23b9c5951d49016e12f826d064a1dcc3ca401785c615b40cf825f04da005c02d82ff0612515c3ca900d0ee70f34108947480b715b40cf801700a219a43338f370572138c940902900b61dcc36c806d005a3b5c9bc947080b7005c2b6819f1e6e517c284903100b63d0a79bc56d033e005c0288fd3006601b43688f3724b63d0c02d946320613cde7e090348f7b19a4332900a802f15b4334866709d20c2c3de82b909c6517c94085091e6e3e5497380170c6a51bc82c40178cd2198c96885950b16405400b90389f2b0c2c7ca4f378ada1ef4334866709c60ae4940858b1f711ef679b92d72902130401987bd0c5e3f0482e5481898200cc02886670cc613843cf87bd0da618bc8eb85dd077651e296bcf371fbe13842b686670cca16447eb858b1fb63ce49c14f37861613a479b8fa925ce3e5696b87c29e6f0c2c0288f371f294a96333866529013e5625f84e9254a4b9c3178f94a9031424311547f86061852a3ec6690cc616542c88e9f002e3aa2a3dc50707d6188aa3cc4c106220872a3bc58128c151d627892a7808a09c412f92a69fff12f425f903d20320c647ff45818cd209c413386650a064ddc0ec8580a54f4de495381c8a8e7517c281902928e63b5c0e08587204951cea2f8503205209c412f808903920c64a38c58d20194706334866705764702a37c4e30cce198c1e685dd0ca2418a801c4fd03513eb6331862f0c623ef41e6935e9f2b3f047e34f4f8cca3ce279bc7c304721e7a79ad4190f290bde0088f1f05ee1be26c3cf8d1f0a3e2418c8f949b0719a433280548f3f0c443cf462d87d618b2450c30b06223f2a2b6c26d04ce08c42158431035251ac2b6851d09f213f41f688a11f82418a450c26704da08c4450827104ce076c3328d871e6a08946c14d878cca088c6c1cd831afe17bc6c348a184e2099c0ed826d04623e0479b88a11f593cee80487a39fd60c1475e456d82a209b413382310352135ca3586690cce10ac218945f09720aec1f687a30ca619542928f4f28de400c8049471060a3cec7d48fdf07b615b2a38ce8f1d0a088c1ed89b48f4710ac21882bb07da09b413382310f463d3ca37947120073adc80183051fc551c6332946d0446089c79b546f9d163e241828f848f470aec136826704620bfc3d18fc11f4a10ac21882bb07da1994831822328db272c4da85ef13853f063318fa18cca122435347a39f023cdc7d687a31f813d3e215843105760fb41368267046219944d489d313c217ec7e08fa104423d3aa35c6670cca13ec3268624a8d33f1c31a9062a8cf162c80a54658cd2199c0a8945f09723f4c27086152059518e3259034a8bf19a433381510572138c25c545b8cd21994a2d858b00aa3ee2a2dc2bb0cd210d433382730856108c0a8945b0b4612e4272850328be51862c58fdaa8bf13042c585190c6a4142a2ec58b2071516e26e84e128b613ac2c88f94a8b71644973903ca8b3162c7fd54579fe63f4c1828ea4a8ab130425f8fde95f303d457c5453872a153476c545189820c0c95243d984020f62a27c355247e412aa1bc297286d2dc63328b70a6af115c9ab544d88ae3b629b2c29f26c94f56144843d27a9512e3ab878108e95126120904aa88f0a148c68e9d0af55116474823d11c1510e027806a807f00fc0af4ec79d8e4f32a20c45527224f32179c45505e550fe1cb8af4a87b028c0e3543b850a058445f543988e247348cf45cf8f561bf48c186771a7e02242e7543784fa0d5417c87ab0f6a460c3ac8efb0c660ab23efc7df1df548262e6940ea35f1a7c8d782ed0a9e4822a1ad3410ead50ce1538696a86313f417a542d88f248fc91843358a9e0cd29dac5550baa1a0298ac29d2741495613c922ea3eb09fc0904f93851e3e4a6a1c2a51a853ede14693148f4b115492a43b7836e1e920fac1f5076d09be13780010a8609740e441979f6e065a3e6c27d276913be28e91f480bb01743e644a7894e13ba7a5c27b1e95499e08c9266a8571eac1a953a988aa)))) (q (q (ReplayFast.packedGroup 6 0x5c3788ed1007208e47f9805b0cd219942c58ffb048e402c19e8f890f720b3693994428473137402d86690cce19940a885891d3608e47c484ff23ca12e41cc8f39108221742b88ffa847319a4332804f28861b442be93631e523fea10ec05b002e19a4333815105760bdc02a8fd3204a1bc426e8ed706ba12e401c8f9109ca1ec475240558cd2199402a805b02a20874a2e84dd06ba516a10ec7bf0afa0aec334843504e610ac21181510b1640e426e835d0b463e641b89050821319a4331856d043a00ac7f782f707b1012e334827104ce19942bc80d50a0a0762015c109009600ac11c4109809600ac2b686690cc6135c084855d1fad08e67e785951fa5042626b802b00963f3c334866702a216147ed84f91e9e12e2025c02b0ada0acc02d80170cd2199c331866502a2012c01e8109098e08e426b82cd068a333467388f311da33a492f84b90eba139428d84f909f633942c2854520a217ac3db42cd8472135c08484c7009600f4015856d00b6005c0a8831907de0eec16687670db21dec74f43ef8cce198c32985dc863319a433384230cc610c41e79019097a0f0425f854d19e908e6084804b005615b400b84230cc610c411c84e1079e0fbc2c7901907820c621f7d00d205a0d141e08cde84730424263804b007a00ac2b682b300b6005c33486670cc619940a88239201a0d1467388f311da33a492f854509721d742c284e50afa40a43db92810a023e4481885f9251508e62c88109805615b433486630212087695a901082ef177432890208213012c015856d02120fbc2ca81770472132c1e08247043a40920bbc017068e337c1e0817720590fbe333866309c2177431786510ca640d438e9049002e1bc47744109805615b402d8017084610c41e7859507de042428c8ccd080e339228cc01700b60fbc0848403070e1462201c58319ae100c66a4583880e100467d451999de101c66743ef87e20fbc6668cd5070e333a084c05b002e199408485190b06334c2008cf9070e33aa2c1c6650bde336c2008cff070e33ca28ccce90bde3382084c4e10cd2198c2ae8665204a4b4c08444e9871e337211cc017207a1bc4771421d80b6005c11c86f11d5201440199425043912fe67388f319be12e42d8851b19c912f63318cd119b216c466b865520410f662c8900c863333d42a68cde848f19a433192b48473135c33486630aba3b6a0bbcfbd002e23cc334866704ce09b40a884d7097213fc27d82331f3a41641118cbe8097012c0158f1b048e15b402d8017084610c41e784e1047205dc78f4247802e0d141a38f230de23b0a11cc6530cca33346728ce907e2338496985ef1e5905de33486630b1e1574791404b805615b478d804b0cce198c0bb85dd0ca23cba0bbc02b1e360b8c02d80170cd2199c12f866304da0544795821107b205dc00c804109723a041968ec3075613e4793404b802e097c211866304da10c426e84e11eee3c8c79583cf068a337c67385b7195900ae025802b048e016c18c8ebd1f8e12fc27492e70f821efc3e191d724b63fac11c86591e6e39ac28c43198056012c25f824700b61964242862b0c5e192c73b8fe31d6e51443e087bf0f86475c92d82390a310bf68e9847280970c640158fb31fa616ac00b825f084609b42188211079e3c7c10083c1196100ae01583190b0640b2015c6650056130425e804a8057091c02d865900561f043df87c323ae496c11c82fd1cea3f7c759851989d200cc10e8f371f861c6c92f83a908b20cbc3cb42fd848e016c28c8f151d2a014417e451989c2016c33386630a3217741dd82cd28f200f474045198ca2191c831402b89d2016c33386630b76138428c862f005617741dd8feb1e5e00f416687670db23af4028879e8b77016c28c862f005641721ecccd919a216dc655424787b21a9c31685bb070a016c00b84850cca198c66d8cd919aa115439082470b223b62353c62d082600aa316c5bb063240d482a8feb0c5a1644824462d8982016c00b86690cc61bc426e855d1dd20cf401c925f0eba1d842be86df06663c1c3f2941f1f4916ee2c583d98bd20c6402d9035005614d431783d91f65160e81a85358ca200ae331866500550c66195831889eb28b42b889fa86330c6402d8017151d0c6606e801709ae4af4133827103be326402dc2ff063213d4875805b0b0614d43d145898cd2198c2ae45838b060c241828fce8b073a7c1808e9480b70bfc27a90eb00b60c6474d8fcb061e3fbc2c0d0090a6b121429a44f58632016c17f84f50f2a15b42438f3b0a6b198c33285348adb005c21a842306c21bc41af45358caa1a9a27ac31905fe005c2978319002e108c21884f5206e492227ac25f04da4bda18cc31900b60bfc00b825f04da515c79a90368633016c17f8017044e40dc3ca822704be09b4a0c422791423a6c1818e94829749c474f830b1fdd016e0a5805b05ee089c7e9823b85ee005ca398602844f016c17f8313044e08ec18c945f09ea18d47d644f588560aec0a884230cd210d413984e30b46005c30192a720390c6631786670cca0c64a3d8fe2863318d47d4423b85760b8c00b8669086a09cc215842302a208ec271903728be1e541ae85a303f2140c1dd83190b1641441e6904d0b3616ec3e7857d06e34b047a443199b0e160c7cc423b84763e1403190df28c108ee0bd9476844f) (ReplayFast.packedGroup 6 0xd1423c87ab230634fc2a191b1129e50444884345877246c41c284af095212840138021003212cc012884f132e037c1a289ed13fe0cbc1f88543126a3bc447d43f1a25234fa1dcd1b1070a0b44161847d0f5611e44cb89f1068b12cc25084a9095e25a449a872911f50b461f884850802284c8d88997109e0b442038283023a0444335865b095e12a425080270042006415e84b3004a0d141cc80df13da11344ff8037065e1dc43f387f10d963cc41de89350e62104c1fe8285089e0ee21a2c2d108020fc42428a1308fa1f741a284070cd6128415d84b3057213841e0841307fa0cb42ee8a3314424334287913707b618e2270c3f1090a100450984071e1a104c5194485868a1066243848908f6120c80f902123251006204840687e30d1420384e108020fc4168840705721eac37e918308fa19dc8cf8d3f011216ac2a18fed06c60e64421440185a210043d5834b8dfa460c33b834b1a7d10061a284e1080d0fc61a2847905a2101c3d5847d09090b461688413080d0b461a2840105a219dc37e83ab8f5611e2168c08907560d1420084070cd6128415e84b30572106427584e313c60b442ee83f113ed138e1a284010756022420c84eb0572101c141845308ee1eac8c18d3f26a2138a275c2b913e6280c1b184530a8612fe23b91cd1a7d10661a2841908010eae1a283ab0cd61abc25f44e188ee114422983fd13f5106614194530ee2153420c9128898f4d043f844bf8572101c33584af094212fc1cc855d225616441959126897f0ae41a28401080e0cac23c91270f56460c8cf88550c6e43fa200c345080e0eac200884f13fe0a0c0138021003200941cc93b113d911fe3bf834c8803101c1a283ab081228cc33584a109660ae450985dd07e316c488f43ab85720eac2449122868b101c1a2840f05060fc4209847f070a100c5198f7f080111fe1a483f1080210242078a1288030fc41fe866b094212cc1dd85dd0802103c51944018fba1eac15c85b1225e3f7c7ee8489098d0fc61f883490f560ff423f43f188021eac3ee83f108fe0fec25f4401870a0ae437e91830cee34fc044854306c612141419351082627ca1a2c407068a0e14270840108060fc43d591831a7e0ae437e86770112138e2a18363090b10244f243f188ea11fc22983f113ed10061c28401090a2792201ca1313e2110420144e1868a101c23e87ab0fba104c25fc40f077619ac25084b30bba12fc519847508a6280a25fc40f070a0a0c15c93510fe21b2c33b8089097e100c92c842307fa131e2d891b1070a0aec0108019057211fc4cb8a21065a143c31c85e90bde17d41098a3d137a4c74151921888ff11fc23a44bf804e008400c802513da0d4c1fe89e8897b0a5c15644858876100a23fc45308a227ea1a4c2830dfa460c1a48676868f0e3c1ca89e2868b0d1c1a28eaa88fb1bf48c18f310782467a203c835028a101a21ac66508ca464a203c47d080e273421a81110cb6275423a87ab0dfa460c33b919f1a7e0d0c48e85430e5a0ea44e8840b13b216cca08898688fb101c4e684350222196c4e983f913aa11d43d586fd23063cc433b919f1a7e0d0c39683bf07ea274221ac47d13a60fe421a447d88b2273a203c40708fa121c21a447d880610ec21ac9d508a6273a203c435070a101c24389d508ea50e423e87ab08821bf44e883c11e6111f615c82bf08ea50e43d585ab0dfa3cc41e083cf13a1101e20384358572100c21d89d50b9e11d2203c40713aa0eae242847f0755101e1c282b908f250e43d487ab0b5645fc37e91830cee34fc04485431fda27448d885b1130e27641ff89d3080e22c43c289a903d60844142891c880f04ec41a4403857a0ae4a04836107df150c1ecc0891d550eae15c8fe71fd611f48c942cf87820b3a1b8c4c91e990ca624d84a50ac101b6026803100d90c661e086150402477a17bc04d26890b361708126848f17649db423b8a2e2fb211cc395071e387210ec6370e7d05de23283a2805b33ec28b8cd480571eac8b94017802e00ac81b825f04da00b41928f34805b00b40bb821d203105de016802b09c6199c33183cd02ed08760158017206e097c084c26d272d017614191991a7d016e75b822309d500b6016802b28be165411d8ff309f216347fd402d80b600aca2f802d0cd20ae433384e3250213fc2ca8593002e409481486f107563b5a02dc02b005a517c27f8772805b00aca2f84e3005a51f42c68ea509f23ab2016c5930056517c02d80170b2a163410e902920723e6427d86f102124144016890f00ba0e3c19484030f290876015945f09ca016c00b84f9204a3e443788ed7005a1ec2084c7eb1dbd01567118e271be23c24622402b80560154031850b26fe4b1a02ac21d00560bdc02a810900b6163c7e98f910066131c1a282cd24bd087611c802b05ee40942ca8108805704241c2856d0056016c00b8fcb043a0cb41238ff70de23b441a38ccc848f00ac7e5821d02120e14196856d00b6005c1a28ccc843b00ac084801709ae08e47fb85851ff61fa432a900880ab00ac02a82f702120e142b68593048e3fda02ac05500563fcc084802b0472163c7fb4055843a0154752423982120e142b68246843b04242c78ea4821308e4084802b043a3fcc0158580843b0bdc11c8d83205204242c3821c847304242c8821d805608747e58ff71d36)) (q (ReplayFast.packedGroup 6 0x13ae20583ff0e5211cc3d586fd10c2283c443905713260b442758a2890c31ca423987ab0dfa1ea43c9917f095e12a438e878510c215ec46185e112a9230e34f88b990e60b444ba48618e5211cc3d4917f0f261eac37e871d0f0a218430788a127da219a450c60f08e61eac37e840b11424fb447b48a18c1e415c31593ed11c92186205887b1362415c4c082d109d6271a38ec7290826102c15d88b5117222c443082e507521c7482b83df267a22a431588af044a440a38ec69f0e39223605b864b104521661cb8834909f0e54a1f480985a221623eec2bb05721f748458303100f0c2c83d48038caa193417647eb8d3e05223f4c3ff1092104c23783a31082104c15d8835071e0b9489d86550fbb0aec15c911508fa44ca3e7c4730f871dfc3d747c1a78a24fa3dfd0db12e91ef691f82ac8f73119c15d82bf1ce11ec61c384768f3f0aec15f8a29138e119c7384705822e1c123cbc89105a229023bdc88305a2281a3b9c2a903c11d9e38e88608ec315a41c047458f5211e2394c45308ae22d2390c1150892464a38ec2d111991c6e1c4832f21ed1c163328f508de316d48c843c7a0ae4e941e346df81420d821a8c38906a10b6e42782db0282223216dc6df146609ec16d84af09521284259896911f624d409086fd0ea2512437889bd0486060c9dc89968de312bc25484a109665124156941b12d226f414888c3109e23ec49a80c7030649ba36fc6f1147a09ec16d81210dbe1bea378c2d114720b6c15c869f216212bc25484a1004e008400c84b3004a24d41468149003e27b450982c30826275236fc7f5201e27fa368c1eb202d1b0e8c5941a8d4f112405081268bf30a5c2fc4639851e049a30ac46707d913ae223806e85b7213c0a0888d05b6102c50980f5132e1854275462b83d60a8c7b546158b9a084c47d816112710b6e16d8a330486090430a899685b728cc31589d5109e05044468345147204ec461829504f60aec15c82bf28363d2c3a986c70c72284c22183cf0b56190416d830b062243e231cc84f0276230c0a0888d04f6506c3a986c70e9e45fc01a8a330c56275414a8809055e03bc31c8a3d08c639ec096805300ea4aa48e4465985720afc2ec8443079d18e615d82b9057e0eec20a846707da17a431f863d05b60c2c1e090f88c57213c0a0888d068a28e409d88c3052a09ec1fe84091442284c07a8997051218aca0d874f0ea645fc3fa86c70f0a4e844de8a3d03d60a8c108934b0c5b16ac971462b848218564de88fb03d60dcc4b445f984f2489c91845cf8bea08aa2ddc2bd0572156c05191c68b47198c08a844b232516568cb81208b1f0e74891458994320b444424585852e0be22c1c7ab23064f222c0c35f068d15e64308141102515b61c4883a887f045421f84348a37037c01b451993be0b4443e450b8a9a248a275c2d114711326264925683a30a8c0e844e381be4652270c9a520ae226223dc9e90a9a28a2203c45705321c12200c38f11050dae4f089cf11620db41b58fb4869710eca0442d185a20d141a4c34905760af415f8419091211ec2418301200a402421c43498572122423d84831fd63f9c8c9434585a20bfc25484a1057610041a2830f06020c34844920121090d162008349068a101c1a282d105fe128415d82b9069611f484584e1060a424432a9253211a213c06c8ee120c9138604486770e061fcc69f82d105fe0d1425082bb227619549298587226911f61888f2086970d141a58707109e04ec461829501c202e4692812e88070584142919504d208321a5c47d0696100a203c2b908f21eac37e918308fa0d2c7988677233e34fc01a80890996150c1b182cf13ca1d9c361924300e6101c4c481611245101e2d9840688030ae41a2840122460aec88a82d105fe12a4250907b0616480488e440185a20aec15c84e10802445c189907888030aec15c84e10802446a270c2d105720c2484082d1060e0c2415c907d08030b4417f84a9094248021a4c34505a20d2417f84a909420aec15c840120f64244841830309c1100617f84a909420aec2718301061a4224200908489c70bfc25484a105760ae48409079060e100483e4349868a0b4417f84a909420aec15c88fb06921eac23c830f06120c4c88d8401222d0d2615c86fd23060d2433b8d3f0112150c1b188f286930b4417f84a909420aec15c83490696448c88a830b09c3422c200c6550a590d1620088fb09c210041a28a33095e12a425084b309c634fc3378543126a213c4cb80df1de1138e2008283095e12a425084b30fe61d6442789350276230ca0d9449048626f44cb8285276d1386200834514660a0c33584af0952128425985ab0bbe467c3f98759289226f449a848583d6113614293bc868b0d14200840b1425100620091fd05a1100616882ff08020e72203c40b13e5100620087ab230634fc2a1834501be1bf48cf8f310f6a1d6414182bd05720d9c220892b080e50444c74407840204eca0d88b888030e1423c43b9829a053c12a4345870a46c41a284790f560ee48c18d3f0a86262ca08892687730e14168834508f21eac37e8f312306467c1df80ef0f5246c417f81110cb6114c398832f06620ee41d1838508f21eac8c18d3f0a861bf433b8f31006a04ec04482af01221b6c20393271152201c2004407855e227c40184018d6202f49a343b9870a) (q (ReplayFast.packedGroup 6 0x100615582f8868b0af415c8361068a0d8a1cdc39705b5040622a810087030c1489d4367a2a6162c8a540df8846198c25784a10abe5024257866309421594211858101be40421afc27112d10d2e25084b30bba12a43118899110e2244a0e85ef22d90bde2b8895e855725d4a368a450bf6289212ed3df0d12116c45e417982f2278c1c889ce82f30e1c1c589cc8203114c50540cf89c2287205ad08108f64222050d1a927bd001e15e82b9000e0e1405082db020202d49c6855b019d02d605082db000e02d408e838f0ef502d605082db0202001c1c287e9016a1002080c0a105b60d1c00340cf871e249a05ac2bd05721b7a050c007070a3ce4050843b06964e7421a40a18142001a056c0d9006d02860a2856d1081001e0038179019e3ce400c82bd05720094050843f04ba040405680b507364baa12ec43d131209748ec40a18556033c79c82db09d611e43da8759014221b449f889f04f651249ac8919017224440bbd15f11ad028616d8f3909d6001c0bc80cf0cca128415e84b305724f5c17b844906ce0d7c39080a10d2605dc19584090bba21541acc35907024594319910a870318c431b911286b344448b6863522c50bde9eb80df0b1e455a155c0cf05ed001e0bc80cf1e721a44345868f000e120416d851909d61abc22182aa85ef04ec41042ab85b613ac23c87ab0f6a1bf43ac886d127e24ac13d9171289203d448c934b1229001e3328021003200948c98115055602d400342ab822a008400c82bd057200941b3835f0a3602b20bcc0cf1e7219942a1834502f21a3c000919282f33ce406784af0942157c1a2817909d6239423282da82f33ce40678345095e12842af85610cca0aec0bc8721051e119c3498141024e0d6489d90cf22ba0f6c4244179819e12bc250855f0a863ce40bc82db000226220bccf39019e0d1438284af0942157c2a1866509520aec00c82b908de051c000919308ce1a4c1c08527082a1e6c0bc82ab218e446c84090b1224e0c2c01782f722610aae15d8483227e440c84490e121660c441554483923a0c1423dc30321290e0615d82b905fe12ac8ae90b5224644ec8679091007a0bda1a2c4af094222842b041018cca119424184af0942157c15e82b923260d9c08080df8a16250a067c0df019e3ce421f814112b60e82067cf3901be10fc28c82db09d6199425784a9070215ec1538345083a119c349915d019e11ec08a828b035e09d446184af0942009c01084b30aba1e6c0fb81270f4e027c1778818819f0aec89d82b92246230c25784a10042009420a82ff08f615742bf81412672033c79f90b5215201cc884909100ae21a223dc2bb2276230c9eb915708f60f6c8674345895e12a479c80df0af6230c14581150cca128415f85a30aba0d121c0cf3901be10fc28c88c3096e12bc25484a11f2615742bd8f3908d60a2c08a8665057e0d1604191a081bf037c20c82db101215a41a284790f561ebc37e87cb0702143c2cb854305b60ae49928f3909d612a425085270a5206bc153801907fa1024430872903ae03649dc81a10392485c47985888e5306bc07081d90112067c3a38277051a048c44a438185b63ce423c87ab0dfa1ea48f0856905760ae419687dd10fa273c13d83810246138e05c8473811203821a2c4af095215ea06fcf39101212bc25480df0af6031c06d40df9e72202420c8987095e12a41a2857b054e0b6c27583990e5211cc3d591830f6a1d643b3832b01be02e40eb81a9268e226a06fcf390cca12bc254857b054e0a340d782750942008400c81d909c64c6c06f81c289c706bc01384b305de138c0fb4767835e1d9c3cb887f26b20b4413d80b9289207644338183138d0d1640480df01ba3ce420c82db09d612a425085270ad20aec15c84790f5e1f2c48386af0f2e0d1428b913f2156449c85190952686165a483c419101216ec1ce486790ce0b4448348099012203a4c4c43d08692026404827b108212bc254857b035e3ce41538665051a2624212843d088609d416d884309d645cc42a87ab0f6a1bf43ac9057289220ac0f5882e9313262479c87052441262620c82da930f008428d4975a8da17c42fa8a2c92d3005c0e24939853a4ea249ad3fd27f5248e14493d2844f089ca2b434593be0d1443e490f828e0e84223870491f7292c168889891ef115422b88d091d7005c138825f0389146616d84eb0d1e168c357438188a619941c0832f26b22734458846b0e0a1c84223851891870af415c844901560d82450c4470abd1b7e22486de90770e5441d487f912a21fc442c27d0ee1160615e82b9070a16023f4c38f10811c768e890568b1f05041d044eb8fd2050446184eb0826102c1ff846f05721c7450789d3145227a41cb869f0586163a38ec4130fd204ec27584510e3a22c443e89cd12ba0e5414a93671142041c4d4471d88a21fa409d839708e61ea43d587930dfa1c7422884eb0816104c461839708e61ea48bf84af09521e14475888513622864151860f0d3e1a5c450857a91d70e5c23987ab0dfa11bc47b89c710f6415c4c089190b9a084c0b088ea91ef0a8c307862b046a09644798eef0ca60e743ee48f3912a415c4d048e58d3e19948c9826504ba1a64323867c918713ac1ff88c310c30b44443887f04fa2182461c1410fd12186228945289d71fa40a0813b082613ac1c78397139d) (ReplayFast.packedGroup 6 0x119c06784ab0bd2009416d845708ea1ed43ac87a90e720a543dc83d1055a092413d827d01be08a443d85a30f3d037e01282db0042033c0039347017212a427584a107fa149c0bd81dd03522372067c3fd0042119c3dc802505b613ac00c8007118e22c445783970a2e090423c87ad0d8e18fc2f4922d114501f612482ac804f0a549b34021804205e409985e90282009c03e85f1104e4cac417407d8042033c0a08854804305e409985e900fa033c0138297004a0b6c00c88f708ea1ea43da8759004225bc448932b095e0d5c4e1402182f217a403e802505b6009c09982ab268e0a5c00c88f708ea1ed43ac87af0eee1eac37e87a90fea4ea408980210cba17c406f932b10f626a421f89ad22e212bc1c5837506f618d439883bd0629037e06f807d004a0b6c0139347052e4d9c00c88f708ea1eac37e805307a20abc439827b22e2048c071803500ea043440292a885570fd406f413382660aac0678027004a0b6c4e1899b057309e411e944e855704cc01080270be226a41558980826704cc15c802112ba0aac4a742b9819e25ba099c07d004e009416d801911ee04cc23a42ab804a0b6c0138279048650b42b6838b11060504420407d8042033c0138297004a0b6c00c88c711620be42f4807d116a0e2c451932b1152097613c942c81bf00840678027004a0b6c00c80df118e22f42fc94371152233432c841481bf037c0bcc027004a161416d40df81be009416d80cf004e006447b84750f520aac10c836f1261037e06780270bde0aac01282db0042276406f838b08f225bc099d0a10f51037e0678027140617bc4fd407d819e009c00c88c70be222ba010c02505b6009c00c88f700420e1423b87a90fea4fdc9ec83fd0656037c27a802505b6009c9a3829726ce014c08993f709da033c356865d003223dc15d82af057218542fb80ff07b60f5c405911b227e4224981856b098200cc03e93ce81bf033c0138019026500860678027052e009416d801908120ff41aa82f927521ea43fa802101be4d1c099c8c70bde22f206fc025019e1ab416d8027003223dc27a83470c2a14645014021804e009416d83550f561bf43d487f5019e100414b93a90d5a006447b80210266037c23684f50e4218c2099c0cf118605241a54021804a033c3568021057a0ae408e827b05a2048c0448037068a0d840a484230b121efc47940cf882604cc3d480cf004a0b6c00c88f702f221f423b814110b105e609987a90df6033c01282db003223dc13d82d1024611dc4ef8089070a20d40bc85bb068904ce013813307fe00640678413284642844ae4133819e006420988b0819f033c1ff8027004a0b6c099834908f21ea415f836b004e0a5c00c802505b611e43d487f504ba403c17b8eaf13590dbe4b18eaf13690dae0138297004a0b6c3fa93f70bf60d5c2b68141110d0afe15f8349804a0e6a15fc02505b6142c0134133852e009416d801909c1033e00c8813004a0b6c17f885908f21ea41ff840b019d04060a4865121d1033e4208027052e45fc00c802505b623dc09781130fea097432e837510864fbc424402790ba009c2048141113209ec013802505b600644689347020202e43d586fd019e048c4a4808901c2242c1958748804f009416d8027081604043d586fd10ba04cc0a08690826721740a088fa804f27845228a0b0032234414a802505b623dc1c5885d08f205043d487b5113245fc3ac827b025e51244bd80b91396457c4854025826600940134133882212242414027881e0d244f04025882212a425983f90c4600942078019000e0aec1a484191162274c2f786e5139e0dac1b79142804b1044207834913b100660128019080a0b6a00cc02508de146c15f80190816291200cc4490cc6045c0128443232611a415f846f0a36001c25b84a9004e006425982970aca0be431182ab054208d44b782690266077a224c2bf004a04dc2058796857f0afc168827b004a11bc28d81010f521ed43fa8759091a292c22493f724620a842f4934b1341123615f802508de146c13d865908120fd424689d3132628b44fd838b285912363318117004a110c8c9844f08de146c08087a90fea185409d885c857f0094237851b026e045c44c82bf112250dc44a86630886464c23488870bf2196443b42bf8816009609b813b101e04ec15f8843109204ec09e802510ba0b6c14b82f906aa1ea43fa83690f561bf42f49057105e1d2c41542bf804a04f416d813b05760afc23483ed0bd204043d487f527ee2172012c13d05b604ec09b80070952128405b870509d61abc223883b004a0ff43dc8527091a11e43ee87b510fa26a44ec86938eb2034613d9448804b04f416d813709d6001c411933b01b604ec05b86af055212a42508021004a243c06886930a523b240c18e6c8d270aec15c832d08291a4606785cd0426242c0b089488c6318544484401852e100230ac5ef2799120e1fc800708ca120a2c7c74f2835040608084748a171d143fa850a8b031ab40a4456d86aa48fc257456585720afc22185cb079d146e16d8007016e1c1427584430d5d146600382bb22760dec8ac450ba01e249a270d3a90ae222d225ec4650d2912be13d84bc89570aec15f861489071a6c34a82a32675120604f81c288f74e448aa4449949645544e3443f943a45544d8443ba3d219ba21ad25d239d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ec0df8274868b19f420e84250d32468c08f4343851a4b347db91d90aa2016a031c50123b214ec031433f8c1e0d6a10dc061240d07a629d850300b50396072821b03d21bcc08643219df609f4338865b08ea1eac37e91710cee03bc1df80f300ea4c0c35883430db60cca16dc7f90ffe1bf438682da85ef1f9c3f8917f0d960b6e09782d19e620c8433b42bf8c524bcc3114007800e46ba15ec00726c90aee003883c855f001c7c342ab800e3ad2136c0071911099e003932084bf001c9584239800e4752119c0070ec9089e003881c8443001c2df421d800e35da101c00716e107fe003892c834f001c73241a3800e3bca0cec0070fed065e0038196823f001c08f419b800e4e0a04ec00701390636003861282f3001c2534177800e501a0afc0072775052e00387c88267001c947406d800e4a02034c0072481018e003923880b7001c25c4029800e00a2027c04d01c64e6c036404b88ce183434a40498096012432580688097018c099804f009605dc0af814b26ee016c189946680b7005c28781a304da099c119805b1d1d05de03180dd262601220afcf8d06263a2a031c069009e012c2878049002e09c412f82670cc61994136864b0ca208cc10781a303b2057c0318489194e32946508c95192e0a04a274063802e09b412f820f02ee018c654415f84e2099c0ec801704da097c1078f811eae057c7ce4177802e088c7bc905902bf07fc64a4133809e143c0258017034e012412f826d041a32ac03186511f81012e0258049009e143c00b81ab00d2005c136825f0ca2083c0318c94809704cc0af87e50095057e02484890266013c963827104ce19940ef815f01ba031c0a58cdb19aa333c2738be082bf013c02492c702664c4c0a58a8e8267013c2878017035501c63ac806b847a412a027c04f009219547e040698cc63e840244063802e018c7ad8f7504023c2a031d26b03fe080c7884059989a2d1461191b1188d013e02480171eda3ecc12f826d1d4a06ac0188063041e40b40ff934f19561c442be804f00b24b1c113405980b23212027cea51f663e440278071206201a4a0f8ff280c7005c0d58ea51f66018c29a900d00d64b1c7c88069026640c2031c0171eda3a947d98ff302be01440318fd310d23c7a0afc063044d01ae18780631fa501a67c880171eda00c47d9866704ce199413685071e8608c411086250c5e190c39f902c80c7005c333825f0cc609b426f820d0ca2177a02cc01704e2097c0e1874306bd012675e805900c6012481a815f00d6005c0348f7c82bf005c7be8049206a01640318ebd02be4b1c034900882bf012483190351f8e005c7be8ebd1f4a0cfc38f920b249a3cba024c059009251ac8314049800e01640248fc7002e3df475e80310cd209b4218815f0ca641749a787110afa0cfc7d2815309fe13bc0cd415f9f8e0abc02c8063002e097c13682ab041e37241128f5280c73f1c31780630472418c31982ab20b9018e3178fc7002e199c12f86630cca09b481a863728d24174312849b02f1016675e815f206a01640a9806320120d7400b8f7d1f8e00c410c821d20ba137c7f5831109b241247a9804d06e1057e03190090092099c136819d0469018e003805902a63f1c00b8f7d0cd209c4333825f04da018c81a84ff0972134c26a84d1272641743d181c503fe3472031cfc7002e3df475e80310616130c7a9806d0da6482c0bb815e80b3099c13682308093099c13680490462012475e86690cce06240318195031e40243898059206a0c2c64c40599f8e005c7be825f04da134c26a939320ba1e8c0ff8caa80933f1c75e86690cce10ac218804900c640247a9805920c60fb411283db198637cc0c687a306161c4c26a903480b3018c8048ebd002e3df433386650a121894326862f00d240d2024c04920c60164035c06b201101667d28fc709ee0aec392805885773e9427b804920c63f1c00b8f7d1d7a00c490682bb20ba4d3c388857d00b301647a942bb8cc61994323853125b208e41dd8feb28f240d2024cfc7002e3df475e80311f4a01244eb80708557005c333825f0cc609b415542af802e3df4333866303f207fc82e865320550aae106902a8473199c3328f0e83fb32a41208cb682f308349504177802e3df40fe8f2e8267099c13685e9046632f203fc0070392071403f91fe80bf001c14f81af03d6436c741811b04de404c014805f2159037e134825b041901160228603264e4c62033c00709ba4e0a01bc00700ce00da067c39704710096003936f1039008611b868b0c961ab200ccbc722fa2f52003c0190f6a1d640034019819e006401088bd004a0d4c16d4007803200842bc80210032227c06f800704f6512445188af24ee226a010c02505b60084003829508ae04cc3f484790f5245fc09780b910424f144134133804a0b6c14a80df026605e413d934728920ab405c8243055624440bb8918855705040108007278a22e41468955129e4efc46e41798282009416d886d268e0504010800701724f144394133804a0b6c22b944a81bf009416d802109d625bc01282db004213ac49f8a03004a0b6c00c802109d6231c22b8295000e0e3c23c93c50f5202e44c140cf804a0b6c01084eb000e033c9a380b901be1f044b740df8266090406f4133804a0b6c01080cf000e4d1c05c87b912aa4f1448c40df8042) (ReplayFast.packedGroup 6 0x47b4057818f06d615a417782f70442340a17bc29504323b149ef8ec10ffe491c37d874f0e1a237c47186771e6212bc73d807501c600d4122805325b5088614f940d035e07648f680af05de32ec8d8840b19ed056e16d829f281a06bc0ec818f06d601b409f826f04ea09dc0ef91ed015e0bbc59d8bed035e0bbc5ee829f281a0c845f781d9031e0dac8f6856904422fc414b92470d12056c22d8be8844306bc1778bdd053e50341908bef23622f9c8f6833f04422f945f59173071e114c76c87ab28a6150c94e8be3206e3fb216dc29f281a06bc0ec818f00da077c8f680af06420bbc16d8bef16762f748cd87f10f022f948b9814517d50b6e14f940d035e07640c7836b00da04fc137827504ee077c8f680af0ad20c84177829505ee0db429a8cbb11be238c5ac84630d123b1476087ff0df61f9c090870d02ba038c73d805305b514d614a85b30486506c276874f21422da21b6ccb91a0a3f6492842f7852a0a7ca0681af03b2063c1b5806d027e09bc13a827703be47b4057819106420bbc17b8cb919e2090c230941b0e9e1d5c8bf8781046a04bc310868b23d6440c1b68479089f051467e42f78c5e143c65788df11c62d6423081450d5e32d48c785a322de45cc1c793591966014c3d5850b01fe1bf42d882d0837b05145b1413f853e50340d781d9031e0dac036815f023209d40de8277014602240ef91ed015e15a419082ef05ee14d409f80db046a04d42f4844f0afa339c67e8d05072a4f622bec57d16ba514c5b1457da53a3aac3fc86850a9a33a229acbef167614d45f142f785ee32e45b381230df60a5414f8f4b2142090c6828f6b1a010bde2be854d05ee0514671457d853e3aac5ae8b590ee21f9c3f990a10eb22da4a0d82430af33dac5b245358a9a3aaa036c29f0cce19948f68669035e07648d9806c86d70a7c12c81f103e6057c1b54321853e06bc0ec818f0cc60a34190815f0232429a190c28d0cc60a7c0d7826f243a0daa057c285015d0bde17b8cad0642326a17bc45708ea1eac37e82f719be415c29a432188ae11d43d4832119ce15f42bc8cbf19160a3433188ef00bd15f614a8457069609ec29a4579a2fe09043c28ff119ca338467484670c1a1a7c153869886430a5422b847519161eac8c19367285e014c17b8cdf11da23c4089857925ca32b42a18a910642326c5ae809f264d15e617b8cdf236214d629a8b5c89d3090c1a542f789d233941dd88ed11e20a5422b857d19ce09f428785a30af232b4645812f22de2a441208141050a014c65f93b716ba16ac77d82f71cf115f62748ce50afa15e41248279195a091c1fa8cbf0b9e33822bec243048232b41238cbe8af3506c3ab87810af113a62748ce909ce33722bcd17319b913a62bc8ce708ae322c548857d197e0a8c307823504b213a423b87ab0282326c8238b5c8b471c1c8bf91830f521656972859308ed15f62bc8ce70afa45bc20387072306164c972457d820e0fcc670457989420a34645453582822a42254c279095106ee00b81ba86830a641a044f588aa1852267c0f50de10b3e01e82ce88fb0c3423e44c38a461da2123c289048d130622393b4807f133c01f41a784c6069a19fc6a3067d12d62a987e28963198c76a44ab84c22492041c115010512a611e92de84670a7c11941cf8cca073a021c4db008505fe268817e84e30a347a041a784e2069a0bcc4b502f1129e233922d036e0dd2251c46706ea1a62250c69f003d1206850874e86971ef423a41578d420d2a0a8c28d0ab64e3a001c00302a1055633192ca82a32ed446d40038b461284001815102aa120427a4153854e09d2001c4a10956000c0ab815502a60a7c0ec8151176a240c146848d81b2070a0abc15702a214d42518241091a2ed447f8285041e173448144a3898209ec25184a90afa130c46444a38962128c0aa8151094e02240e381c3051a1572253c4c11e9512365da9444800705440aa84a10956054c335929d0006129c3838257050a07642bc80b9091a16ec26085948b77054c0ab929e891b09ec2464481851612022d1cbb511a9000e25884a302aa05440e1800327551656455935b137116260f390ae8afb129c51a42f781c60bda2bccbb511c1159632382128a6b2ed4474451b847a146613e87e12339143e13e82430d8619ba285cefb0a1347341a944f5976a218a260c293098212ac4a844ef88ae11d2276cf6505590d06083834089d709ec26144e19cf63f449ef44c388ae0ab47a5874f0eae02248bf8781025e11dc05c838501c1130614a8293115512e609784b781720382255c15302aa0a9425544b3889618e2255c0c703b112a62ad828d2755129e0a284a1976a2052246c23d253a413a241c759283511b635691d88893115c23184611c9110fe11e9300887b0674377442b847a4bb20efc29f035e077c08a828b04ea07c40f98067012e0294014442387124e5220cc397071e2bda200caa90a9a2ad21ebc1df033607621afca79070e29da057c1eb00be199c00b835f013a083a00dc01b002202ba1e3cd3702590e6e32d872c866b0b941c141b7836e0cd21bdc4d30e6d0dd630e861700b50dc6044919486df156c3d04067835e019a1b5c1af23da019e0ec91a100ce070a1aec27b0b2a12ba1adc47706af1f0c1a6434b88ca10f434c80630d350d262d982430fbd0d1e07a83c68377)) (q (ReplayFast.packedGroup 6 0x183c9f688f88793012c15882b701ea0f2209cc28f014e04e425940638d16018a393c4d309a2077a1adc2b1056a0e541ad47118b661462353c45311650f1620e869887570ac415b83c480970eac0258711026e050422a865d0f2e20421d5c3ab0e210b8622f89fc82730b840ef404b8e221194353804b027228da1a7c4650482090c4dd8f5d132904e623284b3109a027c49b404b8e22012c09c814110a504e63938711069e1dec3c7824b08a620fc125845308ae04e4459478f8e2209040a08f5d10591dee0a0885a869f1c9c1a7877b0496114c22b88b30e2204e441f477b8482090c4bf88e3134618849f6877a8e4f0d3c3888141108d1c7e12082431366091c4c846cf85260d2a353c3ab0f4204dc367447f85523d821d5c4650d4d027635782ec80971c441a7804b013a11fc5138a0508ca28dc1c784790f5225cc8f08c9d0ad20eaa23fc46508fe1a9e0a0884c88ff1e8423f86a70d9f050440846a78c1a208c2b48139107e17f6229838f0d9d11fe45d8139108d0fee22989f887570acc15a845306f902761a787110096027452442cd88a628220c0c2b7056a044c22b9302813b119451d87a1026e233a025c09d00961a7c0c089f483d343a44a34181851e1a9c42d404b813a012c4fa8149128d012e04e804b13ce0524497404b8afe4f5c147801f00960fec053409d851e119415882b5013a1a7c51d839503d2286c91e854303020d320f4c2b1056e0ad40c0834d0a86077c2d583c30f8a11e20c0c77d07550276147844b08ca4f5c2bf801f0a8616ac166809d2356012c45d8a1f08ae1e6204ec46505620adc15a8a3b14360f0c1ca847f0f1d012e2de84d90c5e125c158800909260acc306804b03d2027488c90f10bfa1f6c87c872704460602388c46511161c4438f47b987d6401a3d0c4570f711c7e44b87a110be0a54232888b08ae0acc15a8881071e11e438f88710f5202e415391e106fa15a48f6886a8f7b0aa4915434f869e119444584510f7a1ad443c87bf112e0a8c3dc8893056e0acc3cb847504961ea43c9933d0bd24d2c11b88750486223c432869f0312062ca1090068f7f19743cb47bd869e217c1a787a182762032388c71111010d3e2328141109a1e840a084510f7a0ac415a88390f7e0d3c25947bf870e20fa3dec8570f7e11443dc87bc8f7f119442647a182821e823dec13710211ee608982b5056e1e9e32d93028f471e7c50d47a192b6207a3cfc45105620adc23a876504961eac319937a8d9f0acc15a86cf06f91e5e15b82b502264c0a125c2b7056a11d43cb87a9049a092c3984711871e1c42284c5090cdd1e6615882b7056a3fa47f293028f2f0adc15a834b04a2094c9814775856e0ad4981434f81121f3c1a74765856e0acc99e91d306a51d1678b852688cb103c3a2813d08ca05144084465828a20fc232814508c20a5415882b3056a1d9428b838d10b61c7c18a882501721dd48f0837d0ad24f1440f4787801a002400280fb2422193a3bdc95312c23d744a647678bb243a2232c14508c91d961c687108e7f1a940a44465827a1192388c45f0e211196429840f05660ad44088833107e0e3423088250e22216c23286a31ef60a9c9f1882d03c215a439f88468e230acc15a87108ec316349ef4745828a20ca3a1ca2b132201bc511473f86fa47e43c24729854e055a392c5710b510d1e2da83468e430e247a3471f85660ad423091fb025d1c4680785710f0d1c1613e941a8de30a5409646df8a9a34fa361c2b1056e16c4934815c8d6b0adc159810707be1e6438787848d430a242e68eee8d2b469495d469188a60d2a0dcc21d026902c60dc80b08cd32c341c38b188cb316ac32042159fea176410a4655853e060c8b346498c92449c182913e8c930c44185911a8c73394c7318bd52362379a0adc15b168118c60f590008c4b053435a4615853e4f9a309cddd1bc6393c2db8e5e8bef0a9c8dc436d89f61924293400380060db2190c003064104fe001813e8947000c25144a78006129a21ec003087907a600181e886eb000c1ba40638006018a1a1c0030685055e001815680bf000c02f407f800601fa012c0030049001e0018006857b000c15e42af80060aba133c00304cd097e001825e8473000c11c4233800608ca113c003044d0876001821c8347000c0d1419d80060672258c0030961047e001811e831b000c0c64177800605da0afc00302bd052e001814a80d3000c034405b8006016a014c0030051177e0dd8174845f08bc33e45cf88a60e2c21d442d8a863aaa132c265085a1a6a2dfd3fb126a454418890908afb1fd42be45bb850a4bca2bed3b3081915e615281548a6b05943a34483888e1a0222dd31127c21a52227c16d05550db606580c921ca00a21b5c0e300a61ac216dc05300ea4b1213bc50503ae0b2a110c0b90ec1077e14793ea837b038c112810c82b72d449e48b4a827f04640af826e815f04ec16d829f281a06bc8f6856906420bbc0ad80af1a0204fc68282952752113a09fc29f281a06bc0ec818f06d63daa057c29f281a06bc0ec818f06d601b409f826f04ea09dc0ef91ed015e0bbc0de8579046a183c65b8cef028a33ec8b987ab0f6a40bc24141bd853e50340d781d9031e0dac036813f04de09d413b81df23da15a4177822116d23b043f381bd27b20bde2c9867084430a7ca0681af03b2) (q (ReplayFast.packedGroup 6 0xacc15a845106a64c0c12587a90f561ed412987930dfa1d641ef933d22e217a411288ad26120a8c9a586f7114e1f6491785fe801b0fd40028465119e012c11f82b1056e22dc17088a70512003434f88c5030211e43d587b50f161d641e180d10b564edc4564181800a08fc1c788b2801b001445b82e1114e0a2411f800d0d4e11d2006c00508ca233c8c788ad05c2229c02582b1056e1eac3da878b0eb20f0c06885ab118a084413081e0800b012c11f81810cb60014006824d08ae11d43d586fd04a6092c091942f10ae10244ee808901721ebc3bb82b1056603841fa840b070a289c51f82fd0c6a0c52006c23f0302196c0028941047e060422b84750f56001432d8a1705c2267c3c582b705620f0c2d5821302c22412002c2fb07ea08fc0068005049a0602006c23f04a60602002c23f08ae11d43da875926ce123c17d85410d3e16e40029449245e26bc7ae898c800b08fc22b824b047e115c23a87ab0f160adc15883c30c6e16ac17087b50eb21ebc3bb82fb07a2003400480050566512408692ad0daa247c18b83fd134e18c44c245b9847e11d43d5878b05620adc50a82e1078626642d5893d042605844804541847e012c23a87b50eb21eac3c5846505620adc50d82e10786268c2d58289276e272406883ff1485123e17d83d1047e115c02582b3030211d43dc8253049a1eac83093670dfa048400480051f8a3aec0dec1bd0dea247a1a6c465047e0d6c2a18947051a48f217dc541069a0bec2058a2285f70d3411f818108ae11d412993670f521e4c2a08465092e001415b849305661ad499e85e90bfe1f6c36c840b138208dc480891f0312062c74c840905f50d36025823f0302093422b84750f561bf4090878b0f521e4c2a0866b08ca125c15b849305660d3435a933d0bd217fc3ea92112526123c82b8a1b142a26bc34f8799200e08dc18d92c6891f125c158800d000a0adc24780fb0b720f0a1a6c465047e0acc515834d14461a7c03782c90f32401c18d92128a8308fc22b82b1056e15040c08475049a1eac3da878b0eb21834344834d141a51241e1863313651a2611f8181049a115c23a82530f6a1d643d48793056e0acc35a933d0bd21a244d7922f05464d2c4c646898f3e08fa319c5ab0c61183611f84650f4628aa2a0c23f08ae150438f824a8a830eec11f845700960adc15986b506a606043d487ab0f6a094c12687930dfa1d6499e81210a820ab4917863312fe1e1c2ec8eb08a8308fc025818104a609341a987b50eb21eac37e812105660adc3d48793267a4d9c091942f0776091c91780890bd202e41268253001a001415980fb055a484431a86d3046e238c48f882903123a8c74c921b01c112c623289c9245e091c4d14465809608fc08882b7056a197422a930288431634344441b847e114422a8a2a85fb08fc22882fc8757110c034867885fb08fc15b82b305fa4cf2030d1eb00c2036a1a7c1f324090d36506899105c3012c82b80f50dfe1e341d5423f88ca0d3c23282e1047e28ec0258111056a0adc32e872f0ffe4f342f4841b0e1e1cc43a784af0de239ec4b38225017226ec87188f885c3119411f82e1147508fe232834d142208fc50f878f146e0ac415b8421118212c4518834113760a8c2a08995051207ac3068789078616ac9db460d88ba0adc1598793216e0f722a0c04b056e0d1a258c4650842230414a823f143e11741a68a110f1e28dc025869f096226ec350899520ae1bec8bf812d0ef6259a258c465047e287c21088c108ba1ad21a6c4650f1e28dc1a68a31096212821a6c465069e11943c78a37069a08fc50f804b052a150413289ba8a8311943c78a370a82091c4ca454188ca1e3c51b834d009609fc14a823f143e1174156874f22fe04bc4b3884d01720c8449b43c9888619f433c82590aaa153c0ce843d248a089a1a6c465048609044ca82471375099613d810708ba0f1a11fc46508ce08fc132922d12cd0996232878f146e012c13285ab069a17542eb83c8869b09941a685ab08ca1e3c51b804b0b8617141e4ca11132a0f243c8870320ad09962328265069f1084460434d88ca089c4b342658a82012c232878f146e099413d869f14620d3c14a941b0ea21bf41a68a1120ae3d2c4ca80890c191b361d98d3a8c1b119449b8967238623e21a6c7510efa11943c78a3705620ad422186810a8624dc87489ef13fa0e241a6454188ca1e3c51b84b1851a24da210c4650f2d0996232823f08ce1a64153896684af199434d826504ae12c421c853d23b108fe23286211376183451886170f1e28dc1fa8a1108424a6c2a08375047e26547998936847f012c13f81e70b6a08fc07a86cd07911e860f3823f20451506232857512cd1086025846507ea284431089bb0c1a28c43c78a37069e0a4c3d0842101a23d2c3a88089126e1bf482b89950f7e06cc2a885408f7f0a3430e837502ee155c0b788be8f4311943c78a370c1a28c41fa8a110c4226ec30e87a106ea012c23280d10ea21bf482b8995055e155c49b47a188ca1e3c51b804b01a21d4437e9057132a0a243d085ab0d02154449b47a185620adc9bd87508f2f04ec426478f88ca213409d8465118227f4232804b0506196c08882b7056a118439886fb0e9e1f9c9d68f310112259c77d941b0ce208042a18995264e24da3bdc2a708ca078450f81071376) (ReplayFast.packedGroup 6 0x45fc8b78efb25ca1c142cd84c51fe2002a348c2930d211ade356857e8b6f06bc0e14519847a16dc28c46b588a61ec2358c1c3038e134486946a7847a2a32351c28b27791a8606f8eca8d1305848ca81c70ce6362a2bec18b0af9005622580148d0b060c9444667832207fa00fc28d003d18de7db811e8c67047ca194631814a00a2305c44b0b9a482468f84b28b971a7c05b82ed23c6172a00ac60d054e0a3c08a86631f1e1a7c305857f27ae16f42e48329044e07fc2f081f7002a12ca305c28f0d3e15fc8f182390b7a182a312c1832709183634f8fb706864b34305c2270c1650ca2ffc69f068517f608692ad001d172e30282268b73155c2a8805a8ae73dc406840718f6a09e4038456b84fa40bca0d422d845a16947df454184fe048a283c01b25210c8e191860f27d9106e22b8506869b0d3420d453b8dfa4982283c45318b9055e0ab8c7489e7117c2d444b18cce487224cc0eb0051125e14281c8800b0014312436b800a0daa16dc00505b50b4600282d0892700147ac400f800a003a247c0050d81119600286b080170014005441b800a1de21fdc00509310d6e00287b6869b001435e4317800a1ada17ec295182d0bee28b863e85ef15cc34284f306f90b862b485a8859b131c99142bf91ea0afa00ece9d026a00740fb42cb8502514a15bc4611c81055e63985f11875018614681568097018453e813d009504963a880d08097012c59384531625012e0928b2700c2012a092c06114fa04dc09242b5835e49dc17785690172108a0e6c149039a43a2095c6c526a10496530812502560ad434f8b29162645cc3da875901a22bac5578ac5241e2a5a15ac2b5165904ae5308b2b155e2c4c15b9173071e2b643d584bf0dfa460c2a18677233e02242d5943b152d0496530806114fa045c55781251656052458382b5165a0aa405b827105da110c58e84950f561bf482b8ad91e66080c2808663059604aca2382c903d63f32092caaf14c2018453e8117056a2cb405b8ac5035e2c4c8b9838f0f5612fc37e85430cee022415b8ad9050a049410142b794c22c4c8b987ab230646c48cd8b1d08162ca215ac23f16250ace25f82b18b0e4f6211fc38f030315c49ec406185662c9c22b82b3164e2abc0c08061047e2c4c1c782b1158a0dbc583935901720cbc24a87b50eb21ea40d782a70d3e2ca43328113278a076454b868f03062baca24824d04f21cc456c83a701064652159c143047d0ac60308aaf047e4f5c2a18149160e12543d5877d16261c5404484b2847f2abc030828d03021d7c3948ac480c30184595823f164e050c0c08a61158a0ad43518b2916260a5455782b3025e04b40298845056202ec2f481ad0ea2034454b93ed15d50ad65578a61052a2b141598181054e4e042f482b085670a0c383917f0dfa460c3a78f310cee467c69f82ad040202242a1932715b10ac655781af03020a9c14a812f01722a5c0ec82ef02f62bac2548ad9050a05848ca83ef0e8d092e0b7820e847f2cac557823f14c209f4a29895b160d08fe5958845052a168c8b7812f1626014c8b981e9817606b43d541e1817250020d6c6fd230606b20c0c181158906b600282831e62048c3b880e3006a4cda0c0caaf165a06040f081ad152d078655781e103032b640c0823d152e4a0c57541e1955e298454b81af250646545758089053a3d2c7fe93ac83030a5454b8aaf250606bc575818115b2465404481e11e9629820f0caaf152e4a0c575818115b206b614581610e8e06bc78091950426083413081ed03de1364782819b032d0606231865d052a044c13c81e70b52506c1e3856b0ae21d3c081917f0c0239ec03d80c10dce06b2030c4611625012e09e8a7c801b0b5c7f640098a0e0182002c0090096001400682a9047e0acc15a8a010bfa0e3c2b4878312da24f405c91ec809708fc0c08453009620fa0c0c005047e092c1208243009620b440b88291f462092025c13b00090036232823f059a1194004800d1486286c3618a4905c2268c11f82b1056e11d412587ab04821e2c4e48633078500362328181001a012c13d8009148608fc08882b7056a4c0c23a824b0f6a094c12087590961060623282cd047d00362328a49047e0b340f0400988ca012c11f8111056e0ad40048a0908a600343d38a48801b00342e5823f001211945048453069a07a44fa400d847e00242328a09000a0acc15a838f001a1e0c4bc80b91d7d003623280091436012c11f8111056e0ad420d930305c2196c4d18a490b9a24247aa894680130ffc17d81810bd2002411f876513650026025827b001a412c11e823f030217a43b2800905ee18bc232823f144e264434f87430592111c2a1835b13cd0bde002823f03c2114409d884683c307840254181800a012c11f8111056e0ad417688230d3e060432d828300121cc43d487e705ee11da17dc00900960014781860f104606040f0c65b047e04443ba4009801208fa0c0c569047e17f4502400d8eae1e043a886fd047e102c006818106a6001434f8773016e0aa4332804b141a415c4c885cd05920a24109853b068a05bc4974181847e45cc502400d8e9e0014025823f02220adc15a865b0e62114c09d883e801311441fd40058096001411f8111056e0ad400488bb001a232c32d86a726050026025800504f61194467823f0222125c00482b70926)))) (q (q (ReplayFast.packedGroup 6 0x10c494a8274859b16fc84891230a4e13f41c0410f88d206e206bce7f037102a616980468067119c2a8855704060dd491640219da6010a009c2931575002e005846f028e004c01081af050a4df423481b902da02a40194013802611bc005803307ea035c2f483ff07fa16143568a69164a2cdc5808149072e0b3459c40d788de002c010814707fe0ff4356874b0292035420c83a322b2433c884915d259208943738af2802711bc005814700423d743dd87bd00660fd41e883ff00260ff41da84190746043c30b861d0aa6035c86790f5216a442489d84f70df1043e23482ed07da1abc217855b0685035e357868b096a116a019c3f50065025e5878387163500ce1ff846f0016051c010937d08d21b8c1d080330372008c0b6810f21b60ff423c82d90f561ed402386fd0efa1d640448097275a296452e8a5b05861d6a019c3ff08de002c0a3812900420f441fe884f05b2035c84890b5219e448c026803301c61f1c08540d787fa051c35786ad0f7a0ed4009929901ae185c30e87bf0b7206cc24b40d788d2208c1f6841f0af2035c339847d0426058454745798ec6503c0b0872308fa2a3a28cc2970526310a20bc41708e9131e11f8d9e88b7111c157442188aa0a5c210847680430ff40104277844e129a12ec6af231d02ae23286da80431064010402f94b20e2c52e4021801611bc3af800b07fe008413b80ab005e11dc3d586fd20ae0fd453d40ab84ee002c1ff802101560fd4005846f08f21eac3da86fd0eb2415c9d680971642022412e9251164902ae22d845308ee02ac3d5445b962e2c64263919a84ef002c1ff802108de2b745388ad508f21ea43d587b50fea1bf43ac93ad01a2022456780ab08b6097614691a508d209dc8c740ab87ea02aa010c46f14aa29345328a5d04f2090c2348453069609741498a6914ae294c3de8021231d116e8078ae087cf37b472a905717ad008677c81d700410f9629383e389ae06821dac3eb08b509de77c8717004209a413b81c8874b06bc2bc4343a1d246249c6425795e2034459a41399642415c53240d38f561ed43ac856a8107020c59240ab8dfa460c3088a671646415c56f409794be2c840688ae8810729a457091b11671010e32880990051002e1fa800a80470e3c1ca8b028017002c0118f5d0546463c2338ef907fe0a2c08a846f0d5e03dc021857b035e12c402d85b90a6a406c0ef40438a0a0082017c45708a629e2011c00b004600bc22584670516045402186170c3a018c1f285b904ae077c157868d0749010e005813708961bdc2598467022a020c1f683b300860d0c916404381a6019402193110a0a1a8c7aa85b91e89020e233866507c6020c91680438d3a09843518a88805f0ff423783ff0d5e002c0118f250742119c08a8419005e010c9f18203224605bc7ea90cf212201cc2df804d207d008e1fe811507fe002c09b851901ee119c225866508de0e8c09c80ab00461064145809708720f9c1d981f702a6034c0938065076a11f455e41538cca06bc0a94097812e0cea055c0ab0ab60d8a04bc0970965192614a92548a33146422b84750f561ed48c18759052a184459a925515bd184636c927d1df5049e1458126805f11bc0058f25109e0ffc357802e8a331464541453f8d4e2a2a22dc82326ee036a1dac72709fe1c4a1d2cf451d390d0e2ba82030aee155c15740f78aa24dc40ef40858406065a01fc53f010900be0fc918f08ce04741e883fd074a010c8679091216a448c071804d005e03dc37492110d7e3d8c3698719021a3cdc01f8e7d22a201cc0cf845a8573115c628419388a604aa052c7e52431002e052895b161e002c0c982b9072a11e43da8759026e2a143058ae104f2506c54f823d159a4fb4579419388de002c0528b3712b62c3c58d84530f621ed43ac8137150a0a5492a8ae103262a7a052c3f507fe029215cc44b0c220ed41a140a5801611bc1aa87b50eb204dc05282b90daa1b0432442b98b0a0d5410c85f105722b7413c86b6814b04dc14b93a90b0a0d543d4800b089611bc145870f014a07ac1068f3f0d8902960058a73014a2aea387c5f125911b565779251159d0d5e19783568d6f0a5c3d48e8d0f69002e1ff800a8a3329ec539851914e106f62298b1a80170fd41fe846f0d52256c1e88137282e1b5423a87a90f561ed48bf87f523061d6435b86f1081a3fe42f4805300161b9c387927d0ace42e484e9111005e06f2387c0430e1d002e3fa93df00162cd2387c28b276e4cac0f582370d464d7c43792b7016a2af237bc28b26fa049a378cb39166e057459246e7a80a50dc57846d995ba4f2459046d5a82e11d43d59183268e1ade53d8a8102ba2a0a2acc3a306c1154e2ac855300b5194635b80288c932ae49288ac8814f173487440438516029c02146078ca2084223ed08b08fa201c88a43b58c0e190c1da41b9854a06e205ac64901691ade09992aa876b16e40ef402380460ed4886419382c23d5435693d70aa206ac0bb84ff27710296259809726fa0294014846f0d6e064c362c6ad27ad064e3fa917f0aa205dc0c984e08b3706bc8ca86c31e02166a361c16127e901ae13c806a857330b415c8c3e824f049c318c0970c611b061458115035e0a7c25886ad0afe4f5c2ab85e28d7b09e423b923f245d05560f881548b37025c014449985561262005c7f5081a) (ReplayFast.packedGroup 6 0x15a410185a706fa1efc3e787d90fc20f6c6e393991c1519e60d782a7051a0c8406c80c5015a46841c084b10b72089c0c885f68b9310fc09d85c90c5a195c6b78f3d1941195e0fc83f5101118b63fb8dac8be7391472087e11c09172621f813b05460a346d18db30b5a090c6b787dd194116b66d98461052a3d2c83980890e9e1d4c8bf86c7025e02e42d68d6f269618b49db45ad83f220242a5c0e1095710241ce443f895604ec21f8d1327e2300c6a98d13054e0d3c6978265047a323c690806f1a4e10749f185119dda089a21fc4ab04f604ec6ad843f180647bc4998d4707a2463c2338295065e0e246978d1301a20904153930f0e9e1d4c7a583c70d3215a48f086c7011a022c08180fd0bd20df418b876b0a2218fa21fc13b1ab6354c3f2843f1a2512ae34f827b0276300c8f789331a8e356c14a8d130b92195c69780d104821d3c3aa87531e960f1c8bf87390f961b1c046808b020603f40978317091e02e43b586790f42348425583fba3c2119c1e88389065e48b42b4837d0a2218fc2cb85ad0be6152c1fd44ab85120a9c33185e90d16187430b84ab1eee08441ba81a703fe19cc21b467987ea352a32bc3f51eba352c4038d208b9304ec689869f1ab6354c3f2843f887e34840f58373191d10fe6a98d471a260e243ed82431a9610fc30f92f4887f354c6a38409073a34f417a927484bf050409d8b4d17aa2f1c5c782a70f76203c0428bcd04be2eb43f183450c1a2e7c20e93e9087d097e0d7828d054e0c8406c80c5015a0e048d084b1044e097c377434f9ef6183c2f08427083a15dc2ba834f00b6172432b86788f77050409d8b4d171e0a9c2308389065e0a54331869f101e0a340d787bb175a1f8c0198b9f068601ac3a7917f23c204bc05c93c50ad215cc35347bb8d3e2f4414a87bb06422e7c05c827904864d32407c14116f520368798de6901701ac3a886fd20ae0fcc72948099b6630646d48d6f100f090c82b919720e520169788de70b9a3d5467f46d3862e1b4c48f47f79b0236cc3f08c188fd3398463d87e11c291f966ad8c030fc234ba3f1cb4d179a2f445d6845d0482041c2fa822b04920f1a3f0c24104c91f7ea0d8c188fbb1b5c0f581b31db91f6e1d483468fb3378c07a8e4e8fab05340a786008f9f393482b8dde82db05b40144721865e15c439046e588b24fba2c7d2970e0908a6757858e80fb118c14a85f104821b949e680b90ff620040ee873b0eb205ec03e82288437086c17a47c98bf610fa033c08900cd151e11e826487f7151c1fd457385c60df229ac5f10ae5072e91481ca8a070a342ab85348437086c2814155835e0a7c0aa45038a064b1c0ee418b83164ee23e3c7171e611446288851705e11f1607182d08f8716cc12184ec8f7309f47488884869b0a4c39142eb85d20bac1a640a583d6029414287b88f830a343e047bf8886150c33987bf275d010602081968f8307ac74e86d68f7f0b041e743e18bd20f820b5c16b044d0d1614286650d3e17341648fb70aa20d123ddc66500bd1b5e0f582a30dad1ee68c18958814b058414282a303d6045c74e816f033a208c05280da8daf1b5c0bb861f031648623dbc1b50ef50a8613790da831b07ac1508117050a3a740c647b1a30609f477d86710b56150c0be941116b5063674b818d26951e9e22884531c8509ce0d1827300bd0ae622982b88f4702e4057479f871e2ee23cccb7501a234a23cbc27915451e4613e94528f1f114c03887b08f1348b485d81dc8f0f03c407682da8ef70a7c942455d8516027c8d0855d051606bc04f83808cb3030c047c0c5005100e601c8465011d16462a185910cb2077a042c2a708ce4f8c2ba84a30d32185c2bb8663035e0a3401985b90a6a487a019c28d054e06bc7418033084a00041378543013645dc340819702de17141134033854e06bc019932722ee026c0b780848ef3410c5ef47738ee634d23bac4e716e91dce2738d288e9b4f0c3a687148edf0e3c62845db88a6115463244338bb63f22218c16102be3bc421984308bbf2cfc9e18b8884cb0a6413242158512085226ec4dd0bbd00f601e876e896b164c25a46378d3e18da342c29f0d091d9614293c68a330a5428c47638016012a1a7c609069d132e0d782ee86f719141bd42cf89960b3a1a2c69f068913b613d84ec878f0a541e3405f850a017a18cc03d06311d7e1cb8e208eb70e5c70f4743852a3042397c297052a307a394c00b15511c9e04380288e4709ec1a5471f813e4f2a163c2c7058a0d3238ccd850c5635ca38bc0e305b51c4e2298c12811f1b6c047470fa3b6003a37bc39d22110b7616e82ac8d271a4c3da46e7970a01ac5c146e382ba473435a46d982be465223dc45508f51a862338ef90c421a82346c0010d1a09ba36ac7ab0a77460c9cf853a8d8b10641d183668d7f1afc2bd4491a1d612440e246c189fe16e2196c66327ae112c36042d385a60cb2360c22f0b711afe0d98e668d4f119c34583ec863b3114627831d27451a860eb82368d1b150c820465189a2416a30dc4671df108d613481b3046a186c02d461182ca06aa2dfc1610d4115e696385788b0f07241c0855c8af3400c1f2c3e5035113de0d481a109ae494a24bc165034910ce26c8496868710cc1a1436786ce12d62c385912299125e87781c6886305846c591948703072426e81c28687)) (q (ReplayFast.packedGroup 6 0x6bc94183c501ce0fcc3fc8707201e10347fc82251c090fce13d86fd2306048c44280891c26465498b43c597a61ee45d642e18eca062a12acd5d110a1ee43f390a11a5d08a601c80ad02822e3c13d8463052e36d44b2854d110a3aac05087e70fe202342b8917f0d963fe43e3812e829f1d0400740e7822608a2056c03901ce328409d814f17d604ec0a092fb191e02b40928cc51e120ffc67c422988c609ec14b865d095e16a43a88571077210c2092c321017245f467640ad991e118c13d82970cba02b473781250e4a10c2056c663064208a405c80c5015a08ac8be90db1bb5053e0a08b6281cf00e407383c5044204ec0a782e1086e09546158c3d00d608f43a7835d0fea03d41b48c6907e631c212ac43705c2088409d814125f610fc784855108c609ec11e872504a910fe7028dc7201e1fe437e9057087d095613d82970cba01ac11e81e70ea210c40a68254886f17347aa443188c609ec14b84af1e960f1c1ae874f011a038c8bf82db025d0b86110814102762d345d684631e122f3412f8b9f04f208f47d585a884bf4df40c5414f844204ec218814f18ee30f4068874f0fea403c62f414f84f608840d78463029e39141708e04829f09ec80785710ff216a437e825f2429049613d814d029e28bc4db8255024910c6110814102762d345e88bad08c601f42f882410ad24f342d487fb049209e439d9353173e05ec9dc43c58276050497d865d1806118c5bd8d47065e403c1c4857122fa1fe43fe8ec501721bf439686c9275a0df404483d501c21eec6a942e180fa090417040e7828204ec01c80e70276050497d865d1b463064197900f0712117c2b887f90ffa3b1439686c906fa0f541ff8dac81cf1a0c06a86ad25f619744b28da318322e3c197900f08be15c48be87f91d8a426405e80bb0dfa1cb49d680e7011a1b4a157c5210c21065e34f83c482df0a340d781c523420a9c3328e8302de065c2bb85750406109415743f184fe4712125c1eb051a187c0ce817704950d3e34f834e8443060c872822109950eb615192ae84bf0dc49d6416b8c1e4a8c871818321ca06843428615018605ac014422b848633ea110c0c501864994014418b835e1b0a033c3170c9d00e60c5813b02824bec01c82210276050401c806718f231ec2a688850fe630643ac81af1d56022409d8beb232a30ac0358c3d2826060c93b86510049019e09d814100724bec14a822b065e0e24230825f035e019c731854d110a3aac3f3808922fe33fc097919501720384255863880cf11841d683f1035e10dc03387070dfa460c9d68885011237948ca8cfc80cf0a9c33281af052a04bc05c93c503b216941428e8300ce33f40c2843080cf0a140d7854d00023aac47a80668b4b371c3c2855187fe377a21bc437047a384c22cd1b1087f102c7054437852a09ec156874f0ea245fc37e918320ae22147288e1307e649e21f8c2a70cca06bc14a827b0d5e1bbc1568f4b0e9e1d44044917f230604bc44280b91cbe384c9e281d90fc215d40bd8e5908ce128c34c83810bd20a142548de4875b118414a80af017204bc383870b23061b2444282b519f90b464428cfc84bf0a546da854d110a1f343f387f11d560fc48bf86cb011204bc8b880b9077a152c6d4422b9c8e39242a68eab00ba02246768da30806376c3e1823d1c8a3814a09818324ee14840124221a5c2344c60182951a8e0cbc1c484611aba24cc44287cd0fce1fc4755805d07e245fc365808d011604b40979171191e039c05c80bd06d60ef48af86e905a234bc01e851a80734bec5a68bd311122f1c14a854d110a0cbc1c484610f9a1f9c3f7917f0efe04b40978351275e039c05d80bd007106ee0f2822a831704ec12f818b18f639246db8d5f0376066c70a8221003e394c40283ff1cb508866af82211bce0a342df8cfe844308f4132880b1cb506ee6af828d027636dc0d78389266209ec730819b1c2a1fa412080d11cb63d2c3a880890e661df48d081c30a8605649d782c10376379c2018cfe83771e8493d8e530b56110c1d6419b851a06bc19080d9018a030c05681c302aa00a40b18cfe831710fc09d818b18be066c34f83c51831066e1c4832f051a09ec331813b18ee306415381af0cf21bbc4908c3d055a3d2c3a787510112478439c86fd0efa46840e1826f037607940cd8c7100660d0c6159057010a1efc634419b835e0a9c22c85f526a605ec2fb822103b1062e21f818b0d3e066c1e2c2a70c1a10749f186990aea18da0cdc19b07fe1a7c00f8dad1b0236a49788d6f045f0d14130901683371a7c7db828d1ef6183c2f0841d0dda47640cd8236831710fc33185c903160a9c33c80850dde17cc23081af054e0a5414686631e9641cc044874f2342070c1c0826f22fe06ec09780b907ae16941e2822e83170a5421f813b031636cc3168d8104823d2c04486571ade100c650418b851a04ec1518da31b6616b41218d6f194205840c586d70f821afc0d98551086d172614a843f051a198c2e482a7035e19e43778f4b0112468413783810cea15440a9868b08ce00cc1ba9295087248b401f87cf81c21eee1fe839c8d1717cc1c4868a8ddf06bc90a8e6f1d061b0e36186d88d17118419781af054e0a54146827b1e9641cc1e380890e9e1d443a991a104de0e048bf91e10dfa1df43638153025e45c405c93c507ae) (q (ReplayFast.packedGroup 6 0x160cd85510b52050422b83f508ea1ed43ac87ab0dfa1ea48bf83d1002600149a3916f00a614e48b893ad01a2038c044803500ea043420186f311b20c5a29cc45708ea1ea43fa85df1729001622b84750f561bf43d4917f052a4d1c8b78b6b00a609ec3919171275a34646858d0f00f6038c079808b127214e4002455188de066c3568289088e120433f867d0a9e05dc55081411a2a115c23a87a90f6a1d642fb8d190afa320a0cdc5a90282115c23a87ab0dfa066c5c893ad1a2a02242a8419b9eba16fc2d4814108ae11d43da87590f561ea439c8467022617dc0cd80d10c1a2e220cdcc971e7a3d549dc874903361714360460d81a251241208b8716ae0934124832f27721cb40bd90ed074e3dcc9a945bf9eba115c2d481410b7e36946bd8b89052a15522dfc2890c1a34540a485bf194518361c784790f6a1d640a085fd8bee156c0518ef1192e03445ab45f79a1203445b54039a6fa0f442378c1b183a0a242fb8c11072a11e43da875917b617f460681eb1eba3b4c3568bf30ec63ccc0b0803927e61b622fec0d1167e050453745f788de17dc2408bf28bef3d746068293048229bc0a085eb167d17ce2738d688bd71c4c39145d5820e101a2e4c38f1711169e1c78c1283ef169c0fb401d822e007441b45bd801246d441145ad9e7a1e6a2d4c00b154116962fa8af28b0317bc2fd8aee802704ec009457b872a51022aac2410e4515462018ca28a7708fc5c444db9b7a08fc6d344ab872a1e7a253c395094b50d40684481888e156c22d40a583624aaa009cab90026045c56480a509020aa409b8a5315421d8c1a987b50eb2034455d87c1151112065648acd0b0a50142f4874b157502960098ac9159650dc5668aa10016012c09b8a5306a61eac3da80a50eb2034455d41bd88aa06f2236c241151910f62f782f888570fd4378401388562a843b18ab9014e06341938abf00262aec56683950bf60bca215cab915421d8c14281371596294c29d942a884b0e3c58c4345964a0da4574432785520d1215bc38f1635098e2238922846b069c0ed42298546183c91a421f8176014c0d641df84b24b520e5c6132221066e7998161051a476433d821f064e107421285c51d3a1a6c34c850100b50656331832121b6031409f413389b6072a080c5570baa077a01cc26326fa3c7411a8195026500ce01c819b020200ca0cdc19b0d0600e42c08032833704ec0cd8039051a0adc0a08033014e028c2ad90e9029248f48d085ab0d3e394c5ea82291bcd0ade0cd803300720a34051855b2342306415b8039051a028c2ad91a11b6609ec01c828d0146156c8d0833d1242368c4b28d810fee118412080d11b5a0f1c3a7875122fe1bf409780bb07ea36a49d6812101e60dac99a42b780720a34051855b234205045c7419b82760adc01c803302921a7c0cd8db6856f0adc01c8e610cf236ca15bc0390c5e0adc01990e9029200e435686790793186c7ae83f508790ade21580330072052431786ad0cf2306401c81490c5e1ab433c90e90b56156c05182b71de2328215bc295014609ec6b782430fbe1d3c3a9917f0d8e0adc32080b90a2e0f246c6443da8064dc42bd442b807205045ea8679171d0fce061940a87930e64070437387e60f242a785550b86089c21e403982760dcc6978d13007235040a08b7b1dea300c2158d5f08c63c246a98fa70b5209041ff8d5a885734bc11c8d5b0fca51246a9875104ee1bf469083f5237d0dce09d8d13180610ac6af8c8f1a8e0dcc8be826921b110ae01c8d411a2610ac647445b851248242364335871a0cd20dbc1eb20020a2415385d7036d10fe3438e410bf63812218c5e926550fce1db83c9075617542bb843c878b11ac2a78555078a0af417682270ce64bf21e7c0f305b50ebe23191f284ef0ebc2a7855504ee0dd42e286cc875f111ca0783b708b6175c2bb84a684d703bc2fe41b78b8a0fcc1139219036e06440bb42678982111c33185750aee018c113826700d20ebc922868f09060f3c13580cc88570dcc12c818327da06a40d084d707e50ade3e982b7025d0fce2238063036e067211cc2a70d3e478c1f9823904b210ac11381b700b510ae34f85bd24650fce25285770c6508ae1158cb4878b153c2aa819c85a30a9c23382d10d3a15dc2ba845b02ee1554366827685a30a3c22586170c3a018c13b81b704ab155422d4039867a00e2114c42b1b010496130810384d207bc1eb40e589020ab2056c13b185501ee32e81130fea180420685eb01c900e601c8033015a38f46a081031c7e04946ff807b1bae05041428bbd1e12366471c82290b1d01ee0928dff08c601ea081cd410cca040c6eb8d99054e3a0c0c58ce2820738f46a081251bfe38cc230807b83ce08f414a811304fa196c4f5814100d60f1c5de874f0ea2040c8bf8601035a01ec09741259b3208846714033807200cc056c13b18a900ce01c80331c7e05045de827b1b3235040568dff1e1238e40928229847a375c12f8ce2824b118c2d485711c6502b61108124806700e4114866302822ef46cc8679032e37fc71d87e11c7200cc0568dd6845300e46a040ad8f420fd471b403980720a5c056813b028208a463c8b4d0a9a300c02e8eab01122fac60c8221080645a2114c039015a08a40a08255078a2d8c07382d11d5e3fc466242d18fce0b421e2c14104aa) (ReplayFast.packedGroup 6 0x6140d442c98d3e0b22162c2c5044e02da1b0c1870a3a06a20ffc5c1041607fa119cfaf04650c6e8b2913f07b643420d3c1dd03b213e40d342c58ba2170432182c480cb0a9409a806508520c7c18d836083ff17940ff422d854a045c134822d03b5095e3d587b523061d64336825714cd147e66c8cd702ba334215fd0cf07b644ea032c18500c9074e1528117016e0bb40e98577057d0f7637e83dc83b709a40f7822703b514565468369153d136e15281171f5e05dc108445b830e147c0d4444d832248921e1c46f07850f7652883cf8cee2ad21e1d2c3151d0b1611388228567075c766891a84d7061c8c2424b835e0a1495c4245836a4aaa0f4cb6f280a2df20c4cb35280a2bc20a7cc7d1902501462041058506115ca1781e926cd03fe1ca876e81fb0e3c1cb8c44814f00140538141170609ec125801318160a5407e81050c5e115c4a580ff1ace06246b985a322de04bc0a781e983661bf438187ab0fe611dc2c98d3e829f115c14a85a3025e45bc029835303d20b1207fc27b052a115c24a83950f521eac3da935922fe1bf43ac916f0f0a4eb4156805301fe091403a808d029d092e002810507fe35b20c4c1050026001460581490d3e17cc6ba4105800a35c40098c0b052a029c089894b08de05045c1827b03120d4c9a393670f521eac05c80ff020a1bf40918121011201d401a836b01c21b4c16d86db0dd2024407d833d065e0e74372831f0656197c3308e991d4614541754189800a004c605894b1ae2029c0a08b83004235ac1fa8d6c804309ec14a845708ea0b149a3834b26ce1eac05e80bb04821bf4010812281fb001468340a7800a2ae201cc58d0b260282002c039014e001407e8189028209ac15d41c18d6e3a442ca41898ec606241a981eb04d61eac8c18efb0b561b7452940fd800a004c01c80a701fa307a0cdc40b182903f622a8a6f028202c459f4005800a00e400980a701fa066c31581c104fa115ca298d790146100c64b41c183360a5422b83ff26d209f4a298d970146100c64f418983121d8a0cdc763052a4d9c083862b157503f613e80fd182e11441a994530f5630447508f25167d03f60058141167e1c4c058c2850381029e05880050072004c0538aa108ae050415d85ed1a321d8415940b180262fca053c40b17e62a8414a8d0f014e344431580b0814f05047ae827d08ae514c4868b6b1a1203f48b98d0c8073001400980390336029c12584da858b0a5422b87a90f5645fc37e83c28497004c60e8295000a0ffc6d89367020e1c6207ec29508ae1ea43d5917f0dfa45bc0979171275a014c07e80f3049502ae0558332814f102c1178141014e17341ee83ff058a11343688457047e0f3c24a83531b2d0f3e32e827b052a115c08987a90f561adc8bf86fd077235f46bf916f025e45c49d680ff079d0b165c686d105890f0e8b7812f078645c2226cf55194d0f762e68f5517b5066e009800517e6066c68b43c3a75a03cc07782da858b2e547848b848337066c1ff8d10857714ec5ca419b852a1b44058d367020e342201cc01324422a84002860b159500160028013007202c40cd8d1502822e44135c28508ae070636a84748367014c3e281208337004c002819b0072115c23a87ab0f6a460c3ac81b3050a09f477d94490b564edc3d841b388ae11d43d586fd16d6243413e9347004e048c029819d80ea06b20cdc141016311bc0a3803908ae11d43d59183050e02c49db85ab1df502c622b84750f56460c3d4917f15423c943b18785110a35e201ccc1b14de050459f9437183e2fcc1428039181a07ac7ae8c1706f250aa01cc241052617aa010c121006a09aa002c013000a008401c8db91b6202c45c987e11b0a32942428d16816305045654039807205041448457052a066c23a9347004e1eac3da86fd0eb206740e08107016225ac6cd8b9122e24eb40458723006a0dac39e82448163050423a87ab0dfa10f415d93ad011209bc2018ca7192e16ec15181b301610aee5c2848516ad07066d78b8d193e03440b092ff1afd067622b814108ea1eac3c586fd0f521e4c3fa8027268e0a240898d11089a2dac68a890d01fe13d48b893ad0382346401a808b03d6091c15193b71eee0b6c687934b0b560cbc1d485e9033a1cb41e183dd0a66197c16282ea83370cf4226855b01463bc464f8ca3014643a42e285d708de12040a08663033607ac151826f2696187c15d419b833617f2226c1411a222dac13d8353268e009c3d5810501fe1bf4486812322e200d4125c33300ea02aa0e0c5f703371d5c3c083528163092c9a54039809600e4564804b03362a840138107016216b41238c96816302c40f5844d1511066e2378aa1033612cc225828925fe02040e0845a8337012c0c4c027020e2aea01ccac908de00e4550848102921d9c05887dd151102c605887e1157502c65c58341170902060f58289022a12cc979820d2026020405840399e4a2a82010cc1714de050459f83530f561bf49d6808917b6100c5f94005802600e40028db908ae4df40cd80211b3a12543d586fd1a2e0a140a08ca5172605843a493ad01121ac2010c29508ae05045c98723268e090405c8d85194a345c0f593b903120a14010419b8016345a002c19b0aa216a40a0845708ea1eac37e87a922fe00144b58d9b172236ec9a3916f22e24eb404684e70e2d))))) (q (q (q (ReplayFast.packedGroup 6 0xee4082417189ce3fe416d8e7a82cf29445568ab31036008209ac4531691046e8cf8b3c821f0a649b440df820e0f1a01bc227054e199401b866703b901ce237802f028d013e22b85da809b046c3db402f82760134017806501b6084c09b804f111a172c1648575230d01962e082c4809f00bc026846f01960ffc401888d0826012c2de81d708320e8c22881a9151e2a745aa847d2872180c744404d826e0134237802f01b6013c0f5929f03ae1abc05b404f88de00bc026809d08d60a94027806500e6085c2ce86291e2e09aa039c09d01b6032c064821d055614e49858e730c52096c767406587ea01cc10b873706f61da2027c46f005e013404e804f0426037c2ce80651d9e18a2032c46f013a0ff41fa861d07d64adc39b84df07460192027c46f005e013404e810f11ce05d402584511f9a036c357855f03a6013c105853308ea32343d5918326da2a6a087c02f01b60acc237804d013a0a9403986170c3a05c405ac227046901961e1847908fa1eac8c1851e809b00bc3328289009a0194106821303de175c113822d104501960178289021e013406d846f016a0192087c1eb039d02d614480cb0192059c29c82ab082a116c26d4065805e0134025828901b6032c06482b3016a16ac2eb85c506a6089c3d688230d8e17a40328a9a816b199415281171a8a0844136817103b50196236863c809b0a2406d82a508fe09dc1fa83fd00e602cc1da82d9008e01940b882b30a5e076c26d861d0aee1432017c137005e07ac764804d253e3e0c8f3874b0826191c2b2864d0c96180c05a404d809a11bc354802f03d64a7c0c8874b1d92043c1098603026a188c24f8529005e013423786a9021e07ac7648213253e06443a58603026a188c24f8175095a479c017804d08de1aa40f5874b0bd23b24027855f05a614cc23c87ab230632342c28d0302ba2ce209ac21303d64a7c0c88ec90e960ff403983eb02e214b405ac0b508de10641d191092246433c85a915b01c60c62087c1eb253e0644764874b08de1674912869507fa0fd40eb92b70e6e1364362406587ea0ff403982d9271500be017804d009e0134032404f8ac611bc01183a1007b10048ab402f821e013c10b802f067a0134237841308163bb416f86ab08320e8c8ad9109216a433c89180e3059e477401e410f805e013c02684130092043c2e985d1054a045c1b081fe821f194c0d540eb9c1e0da472a406588de1aaa027c447005f013c02682a5005e085c03986270a7603ac75c84090b8e084c29c81690216043c032841908ed043e1ed80288217067c0d340eb8c4e11bc354804b0a7611d43d487f504460d6410984150656067c10484f5056d01ce9be810e80cb0914044810a805f01942208eb9009a013c039853b009611bc1e6802f081211e40758089271606e4214855881d71eac37e87a90fea0f3c53480a986d2295a032c04d009e01cc29d846f030e022420a80a900ca0324065821d055603ac20f842f0b3e4dd41b24065854a04d41228427083a019424c40a982ce02a20c3c47502170f743d54073854a11a4915937d07ea043c298935f02ce0ff494383ed076617747ea81aa809f01cc027810b009a4df4087838504263e5c0de8a510c060d8c23a85430f56460c2158d3f0311013e0c383f5009d061e085804d08de1aa40c3804b0a7611dc3d487f50446189c237841504aa0cac1ac4223966e0da45774187809a11e43d591830f521fd4549842b15364cb4546410b809a042c0c383f50a7600be1c285ab08120f3401784750f56095c37e8543204e0f3a0c3c10b070a16ac0268263009614ec1118475030e1eac12b82c10dfa150c1b18a5101120f3a131c3fd07850956104915d1ed20afa026c289009a07ac94f819109b5013602684e504aa02cc2e68217202e07b40dc841d24120ca48fb85cd042e405c776826903da15846a1821d0a7a1c9a12ac04d09ca173414484830a9e0954131860703de0d8402d404f80961144027847689cb0134223c3ff00e50e061b484f515dd088e5908ae9280a2c920c3c353075241ba0bbcc8716aa0344648410b88f21ea43fa8a9b153e4554546404d88de1ab4026804b021605dc313846f00460e848ae820923ce0afa0bbc289088e19f42e282550cfe153c02d818708de05dc104845b08310826313915d21ea4424111838082ef171412a854f00b6116c1d1410b809a01ce0258353009f1ea43fa8514809b11bc356812907a211a49be81b9009e059c1fe83a30832442485a90cf212201cc071804d02161bcc90586ba809f0a94915846f0d5a0a2408b804f00460e840bb88f522122acc1048f5f123613fc8ae863522a1082673e8a8c82ef09a47bb8594809f0a9423786ad0512198c08b844704aa19fc33e854f02ee165413a8209009e0ff420c404f854a480c1e8812909ca1cac1fe83a3216a433c848913b00e64544185804e89cb13941e883fd0746442485a90cf0df243d22cac46f01be180c1fe83c307460b3454742d3870a0b4c20c438195de17bc57941038cca0a9c74182850146040c137815282070a140d780a3012a092c0e48381020600a22c6c45317f90cde2b88bfc812b06d40618337012a021a081c0c50205106e228841a84ab126c24e82548afb2f943bc8bf08aa340ec3d5453b88aa1e9a29cceb9043914ce16b8f971fd90b162e882c487b7) (ReplayFast.packedGroup 6 0x1c09d80cd009505a616b81b8819b00bc09d8451002611bc204840b08e20e8c0d486af0f56046c884913b259e40bc1728afe80d3001c0bb82ed002611bc96e40078276004c040801302ee04ec025802f037a2a8422884770f6a1d640048007088211ac332846f08120e8c0668169078a187c1db938d00d23f820b4c8e7039e074a066c11705ae0f2c06683cd037205a424141d395a201ac57141cf859a0db423e41bd8276114423b87b50eb22a840bb88230276036c00980070aee075c133840903be0f940dbca9b151a03445274177802604ec0bb812a836b1144586843b161506ce0ae8af08353114452a8a650876299a0bbc13b02ee2adc14b823f087a2c5a0bbc40b002505a612c83b0802704dc0094167871e2b02009c17702ce04ec0d4816900260ffc56481aba0ae1bf43d581b282d3059c0d4813b02d21ef41ff81aa8367105c1a341ab84f6046c82b86ff0dfa1cd43a8806b03660ab412783f115de06ac54d41b384861a8457741ab8c424fb20d4c13b00960d4c3d586fd005e294482b8aa282d305a40bbc13b155905a60b3813b02d2004c82b86fb0dfa1fd43d58421156d05a60b3813b02ee05a422a811b20ae1bec37e87f50f564fdc23b85e927da49b20b4c02f02d21bf43d581bd08e905de0bb811b20ae1bf43d5835482ef00bc0b486fd0ea205dc0c3c06b15e505de0178ae082d3415c5704167827629420aec36922ea01aa0a6c23d04862eba08dc02f154503ce1c78ad480cf0e3c5554037a6ce041c5d7843d176500be0fc80a7006e102c033802f01e6050459e803701e6019c017811b01862f6208dc3f518024d245fb8451069903ce08d804b08a203cc0a68a8700ce00bc6038b3d04fa01bc9a486cf17ed05365438067006e00bc2ec879b06ee084c6a280f302d207bc130846f0d5a089c5268fb1279503ce017922280cf00dc2058066811f1f9c3f8917f0d9603ca039c6fd011d019e01b80730282019c0a6824716aa115c0fc83bb08ea4dac3d487ab22fe1bf48b78c93052a115c0479304829b019c039814108ae11d43da875902ed03ce096808fa2fe196c089812f0faa06ca033c03700e60504237811b011e030c22b84750f6a1d64079819d00cd030e0f5818321ca4f449868029018606d4177408f8bb21e6c7fa8377042e084c6a286ad04c207bc0f68169044e0f5c1f9808e82370fd401b40f396fe35840688d3280e700dc07987a922fe00dc5438073023601be143806f002e4bfa095c3f50095046e1fa804b0f0a2a92079c4790103102420c4079804611e2037c28703d6439402693d11f1600a201bc03700de00bc0a08a6c80df00dc0a0803700de01ec03c808080f70a1c08a81eb053e08cc9db407987fe01be14a807900de115c01b807b08ea4d9c3d5918302822a1c02581070c4a34cc695815d1a6101ee03c806f006e050403d808180960a549b38107154901ee0a081b7010101e603784671eba0a9c22b803708de01e43578475261e1a643d587ad0aea17a48c186c706ea01ec2d58eeb02822a1a03dcefb1ac234cc120863c80f301bc01b814105a23d74552845708ea1eb436387ab0efa12cc0448ab30e5209042c88351155501be01b8141150e2adc7cf8773280a2aca01bc037005e03cc6048b3d00f201bc602811b18020d4c3da875901a201ea08dc02f1eba09dc5fb84a717f503ce01b807901e600bc3688bf705360cdc9d440f3805e00dc602940500f72fdc14f818717b1019e5bc810f16dd00de03c803700ce01bc3ba8b8080cf115c01b84750f6a1d643d4873923c201e45be806717022d5403d8b79021e3e7c5b7407ba68e02e414a8457022611bc7ae846704ee2dbc5b9944904820e5412682490f1215a43cc832f26060df41d382e30d4e0ff437b4067853a0be421881e8806f115c03c84750f5245fc01b85cd00de1b4480b8d4504c2497469a878507fe356201bc45708ea01e41449347017201ec03381eb27a24edc97f8f770b8a00da033c7b50eb21eac37e9171275a00d403a80890f5245fc8b780e300a602e4089846f01e6046c48b8d2b154a34b416d846500ce1b6c19980e1065e1054192831f0dca197c3308e931d320ba4163411b81a21e146aa40f380f209dc1e881670f561bf49d6808908de1f3a03dc27b08ae11d43da875928361eac37e9171275a00d49a380750f5245fc8b780e300a60a540fc812b00f60f44079811a80f704343798317029a251403d893a825709ec3da875901a21adc6b1411b9a6a245c0b840f383d60a7c9db932b089a08c2077c0e302e101be153869f0b9a01bc1648d27083a1a6c9b0822680f300bc0d48bff005e301c2c6802f167a0a0c088889d0256514c6028bfd22e60e3c3d487ab097e47843c986fd230615242a281210246046c07980ef077e16bc1ff839b180201e4175809107be1b6c1b5835b0ade0e0a0d4c1cf0352115c0d58b8126d62d547cf81c116dd073e0d4845703562ddc9b585a302562df43158b6f0f0a2de435c8c9d0a222d520d5c1a9033b0a54141865b08ae044c23a934726ce1eac02986fd0772067409141a98352359411f8d4883530a545bf827b08ae06ac6b081a9268d06ae22b84750f5245fc3158d330f0a0ffc6ab41a9869602e41208c9322be34ca0d3ca470cba0ee20c4cbd709ce2f220c3c1831e3905d622b84750f56044c32d82830256)) (q (ReplayFast.packedGroup 6 0x9c09d8b3e804f001c09d81f9004e2d445a491730f56460c337815b08162d3a013c1af02a22d1c0928b530cf22d243c78b42802704d422b8013004e12543d59183110a2e8c0538457092a1eac8c18885000e062433282a71d06062c5b34027802604d4003802717462e640538037174a115c14a85a3025e02e404c80a304fa06bc15393c503b22e6c1c791731db21eac3da854323061d645ac81c71df61c141778185247605942d58b970052089c12081f50c0a2e8201bc27d08ae00e41588ed8804f004c09a80a7000e00dc0b78007035e0a140b880a304de070c00b877b004d00de003803702df199415381031d06062c5ae4037800e09cc142802788ae009c5e48bcb175209f40e04027871e08fc5eb8bc304fa3b6405191ac8027029c09a829508ae05bc24a87a922fe47843fa839526b202e4003828d035e0c840138b970f0a2e740098ba122aa2e9415393c5010a0d0c5cd85690d4e0cbc2b94013800e1fd40cb8012804f001c1ca935901720c8414a800103ee00dc22b84950f521fd4003802704be07a20fbc007000210dc0f4cb6909ce2d7a0b7c00702de2e640538007000206545e18ba71e122eec12f8b5c82df0a34051855b2342029a09ac13b16820014003816f16a209f40f48b47026a514a0f4c1af0146465459d416f800e00045a98125847e2d22000c665054e0774741816f0cb2150c2ab812500024632085c4d7021504ce25d813283c70a7c9f241df872a1d7a0ebc28b03ad077604d824a82ab115c1d74119823205520edc117074903a60538d6e814b03a40fb409981320292002c1f90009075e08a832c83a7117c17b411b8f5613ba033cadd262a2b82004c4570aa211d2003c0070012019c554811b052a115c24a87a90f6a45fc3ac812f00d602e45528aa122be2a1a003c007001229b20e8c45109d1073e53d80c9150502ae62b838718c5019e00480ab00ce11e2055c00901562adc0038a6d052a00bc55187b50eb201ac92a8aa51566183c11b8a8703062a82055c009005e2a8c055840b156606f62fc812a815700240038a6d155a115c14a81bd156e073c0178aa30f561ed48c187592792495455a80ab156506f622b81bd039f019c23b41bd805e1e5c3d486b7154a42845504177872e11e2064c58306a502ae11c8aa08013050400480ab016702e49a340ab816600240038bf30172001c0178bf517fa114c8b987a90f5a1ed406491e10d8e1d640358bf70812102c1fa8bf9180a3004121833501560bea059c007244205dc05941a997624f245d5417788ae002405c8295025e1c343ff917f0e9e00bc5b6806b24aa2dac5aa817716de05ac5be417796d62dbc5c093df0ad21952004c00708de00240a3417381a61ad20b8cbc1178650dc5df40fb984a1ad461340cda2fe044c32e829d0faa05c2034c46f02ed00fe22b80690929009e5e793c317890026004802702e60a5422b83bb268e11d49b387ab0f6a1bf43ac80fb24aa102c68a4027804e0024066845708ea1eac37e829526ce4d1c1dd846f01f600fc9d680890a9505de1ce80e0819b00bc0038bf517f60e5423c87b50eb201ac5fb915f17b102ae2b485e90c2a2f62013c009019a05dc19e83bb08ae4d1c013847500a61eac37e80fb007e45c49d680f101da01d448680aa82ef03340b9c00717e5033600480cd067a0eec22b84750f6a1d643d586fd052a4d9c9a380fb007e01ac8b893ad01e201d419986db06d6245c8af88d281f7014c0178b6d122645c49d6803501c603ec03a870e819b00240668007071e2ff2066c4790f6a1d643d59183000e00bc5fa8bfd00d608fc5fb8c09081630143378c0717b207441b94081847a037a023c2a7245a078c2f4817b09510026040804708ae0a5423a87ab0f6a1bf43ac8009007e415c03592550ad603346a68d2b1a9e0d3c68740cd808e020422b8295001200fc23a87ab0dfa09e409080ed01e2048c82b87a922fe35444948170801311d43d586fd005e11bc0048723275a02240538c8522be038468d839d0482104c69140478102001c02380b3019211d423c83950571020604080cd052a115c19e803f268e11d49b387ab00a61bf48b893ad20ae03c40768075125202aa066c081000e02cc064835308ea11e40668c67072e0ff462340cd88a606ac20d83ff18c103263d586fd20ae2ffa059c00716790206040829508ae0cf40178009268e11d49b387ab00a61bf48b893ad01c600d403a8913015502060038046807f0a5422b8279069608f401f40698f5600f637e803c808f00bc5fa403f96d62d548af8b6e807b11cc9d6401397364e8c5d24009805e2db2003c0070012004c09d8409081611bc1cf80230ac61abc01e40098012004c221817707ea102c20480db000e04ec06585bd007e011c05b80630a0215d40eb82590756158416a88e6808f004c09d8177000e036c204840b08d604dc1fa80cb0b7a00fc01180c9088611bc1cf8665022e439c02383cb08720cec24e853d06da0d9a023c01307ea102c873817701b6032c2de80070276008c059846f08120e7c03490a50c3e08740238081019a135c1b340cd805e0db4a098172810300bc9ed818307c901a647381cf154d00fe011844308de0e7c2358665022e208c0eb84f7007e14bc21c83cb08fa2a9a003c013026e0fd409d80130102001a004c13b1541001e0bb80690012) (q (ReplayFast.packedGroup 6 0x11dc3da87591b7e41ca04cc0070276004c62291730f561ed48c18759013231348cd9047050a308a04cc13b0cf2034461940438012363c05380130086002413f845712ae0a5432482430ea21d5c1e38f4b269a1bf43c091f522e61e1a039c0730ea1010e02180098026039c00380090276026438081af026a055c13d816f072e11dc3d487ab22fe1bf40928123011246540ce8de882df0e5c23b87b501a61d640358e1682af026407382950026001c004813b0e0206bc237815103d20e7423a9357007b1eac05c803c826b004c0738007001204ec01f80990e0219e4110839708ee1ea43d5917f024b1bf48b793ad26b2014c03a8d0111fa06b2073c03f000e002409d809918c20e2c380801308ee1eac0738c2d0002056a073c03f00120264003813b0e02004c630838b08ee1ed43ac846f0e3a01ac6358c3f0cf2088407383f50d5e14bc11d82e5043644fa04cc099007e00241538049024a04d40ab801308ae11d43da8759000e06740688dcb19923a0c0c54157801211bc09286af000e088429783970a2e454406e80ae826b026422b84750f6a1d6432441258012026400381af08de05441ce8124810b02e40428343278a076496386a6824b004c22b84750f561bf49a384e32759026600380090276004c237812501321abc09a8397029e11e43d587b5208e1d6414280d11841053e2528c40826b04ec02482210a5e08ec81990db17b9049601f80090276004c04c8125026a173c2d9851b186d04d613f8c631882090c348412588de1abc003813b002608848c7841b072e11c43d5918323362fba04cc03f000e002409d81af08de0a3433c8151072e0e7424885170132133428185270af211f204cc52f26e64412004c0a7024a0a54009827b08ae02642378475268e00249b387ab01e21bf42a08075011202e44b5836b0db603849998090824b026409d8c1a81df04ec61640e7827631cc1fa8c6a8133004c09d80e701de05dc04c80a681cf004c07780e70276004c0bb87b50eb2034460640e781ce004c077c45708ea1ed43ac827b2836090c05340e78276029c121803f000e039c87485ab0792106c23a87ad0d8e3b9a073c243002606ac088846f072e0e7423c87a90f5a1ed4363875924aa094c3a18c13182a145c5ed8453065e0fd431f873105fa15e41e9910081331eac8c1919b183900fe0038099027600fc00980e71c62313c14a8cdb044213ac1208dfa81cf00fc073823f1c49039e01f8007013204ec0d7801301ce03bc09281510a6a0622092c53509ce37bc1ca829d05e617c46f840ef800e04ec07381af00920a7c1108eaf1e0a03bc3a78191031e0e5409f8199024a4a340b8829d24a904969288dce81cf08fc6224099807e364c01f8d8f007e11bc3568013000e02640738149286e3642073c0a71b12090c0734099807e010e09d8c0e807f00fc00380430276004c04c8c7f072e115c23b87ab0f6a340c37e875904424eb48398e19011208f42018dea813300fc003804300260e5c09a84790f561ed437e87590132034414a93ad24aa022466584031b9902660098043000e00fc1cb813508f21ed43ac87ab23061bf428b846f0d5a012404c8125029d04d6003813b002611e43da875901a22fc41108c4281df115421a403f88aa001c0218013007e0e5c23b87a90f561ed48bf86fd0eb2033475780ed1fe241ca076cff9137e4eb48b8803501dd033609d823f18c100fe22a8007008604ec00983970a2e11ec23887a90f561ed43fa91830eb200fc0928135053a3abc9e181751c1100fe009845508e21ed43ac87a90fea45fc23d846f0d5a001c0d781510132033492e84e127860754009846f073a00fc6fe40cd827649442c2856d09ea30840ab825f26e502660d78151044203b2021c0cd1b760264009813b014e1cbc12180430e46115c60e40cd8132004c066813b1836029c1cb816e819b029c22a84750f6a1d649284099819a36ec003846f0d5a052406681df08f21ed43ac813b013103b61ce852f22a10336003846f0d5a052400981c1027607a4053845508ee1eac37e87a904fe306c2a091f5006a03b406641e987221d6a0e0c13b08aa11d43da8759013302640534189a86e37e20b8d4371ba905be22a847701a636e20adcc7d1d4e30b20a7d3ad01a206740448e1b054237b20a6cc811d4e30c209ad441286e17a4617932b029d049609d8013233649443248c8081331cbc92a4043a4aa462c3374039872211c41618356802705040094027898e3652009c013004e115c01c812500862e4c1658b868087049401c80990b92115c13c81f9000e4d6423b80b917261ed45ab850f289a1d645c885430dce48ec114860f27f2010a092c03908ae001c09284ab26b211dc05c87b50eb201ac0578bb105962e9a092c007052a115c0518125070a0e3c5e485a309710496003845704f24d6423b80b90f561ed48c18759283601ac057814d081606a204cc099172600dc5ca4099800e02641c78bc9006e2f2a04cc45726b211dc05c87b50eb201ac0578bb1006e2eca01cc0070072026422b81f9026a12ac23b81250f6a2d5c34f87590dce183c92785e70bfd04d604c81490d3e049614a84570b921af45c84099852a115c13c81af032e19e40a8814d09560b7201cc2bb000e06bc0a8845709564d6423b80b90f6a0c843ac806b175208fc5d940278026) (ReplayFast.packedGroup 6 0x4449ac84770f521eac0ce917f0dfa45bc9d6917100ea00d419986db034e0daa01ec00908260014015c457002611bc1ce80cf26b200f423b402788260022010c0050042009c1c28007014612dc9a34027867a0a54009827b08ae04449ac84770f521eac8bf86fd22de4eb48b88075006a0ccc36d836b077219744bb402180420024209801308ae11dc3d586fd275a02249ac80b900d100861ca8026800b001c002813b035e004c0108151005600e401f8c5b2362309c1708be4807f00e400381af02a200ac19e803f22e60e6400380a301c2002400987ab2306411c94e8d3f037e4c94022822122f614949c484b4807f114c32d8013000e04ec08e811101fa11dc3d587af0dfa460c8238777275a45c48cf8d3f050a00d42628059007e30a445285af077e0f042a293030662024436d835b0a260b9c18a403f8f6a1d640098007027646c40358c3904422f9a01cc40b001100ae003813b18c608fc8b98c810f6a040c3ac802b185d0086009827b000e001409d80090042102c01c8c5128a60ffc20d403984f6114c8b987ab208e0a1401c91b10f22309201cd45318a500860048413004100ae003813b00d631041108bee8043004c003813b0012033c205802118c6315c6268c6d08a645cc01c871d0f56150c61786fd27824c9a010c0cf08de0e740098007027606bc004828d032e124402784770f521eac3fa86fd275a02240108c51188a316c161871d2246053461386890af90086003828d0026033c09d8009032e013c23b87ab0dfa4eb404491a10a8645c43d487f5004203d40a6831d007205c2010c23f18dd0016010813b0012004c003802b0fd600fc229800518c6102c61391b118b500fe0098009014e169c23b87ab0dfa415c0cd402b8e26004c0048007014e169c608847705961eac60e86fd051a415c2508c14804304ec609823f183d005e3d587b502ae1bf43ac905700d6383a004c021002e00ac003800900da008400b802b08ae004c00380431c6a11dc3d487ab22fe00fc1708124807f005c0158e35010a0a54010801308ae38d423b87ab230600fc6ec88851bd1021602180070442004c015845708ee1eac3d4917f0042005c092406d81460e6407080b908ae0a549ac812f071e168c725403f89d608f47038e0102e6385a010c007008606bc0a880170056115c009800900da00840008e3508ee1ea43d587b522fe1bf43ac8409007e37243c283fd1bc100fe82b806b1c1900860368007008606bc0a880170056115c0098e3508ee008401587a922fe004c3c28017001209ec1fe86b71cb900863d586fd0f5245fc0768e18802f005c010802b08ae004c003804304f60a542758241007e021408182e1197e514c664408580260024015829509d6090409a80e707fa371201fc02b000e010c14a845703c202ba00bc021002e004c015800700860a5409a84eb048200fc1708cc9006e332a01fcdcb286e373200bc021002600ac00380430442005c09a8cbb286e32e2010c0070086008433c800900020a9c34181af02a20a34015845700260bfc14a813509d609046e1897d1b8207f48b9838f065e140c3d487ab0f5e4d648bf91e10dfa1df43e580b9017a02ec8b793ad22e24f14044808d01c615a4113826f23420dac249837d0b32499c0a985430eba0fa4983916b275e165ca3f909a8043001c021803f00da0214170802b00260a5427580210482332a010c01300560a54275824100da05dc21e84e7135600847014085802600ac14a84eb048237342738dc280db00ac003804301660c8201fc013026a00ae00380430276004c01f8c6100da02140fc815b0055021601f813b00da31f4009800901de46c42048c6a80db00fc0038043027601b463080010cf203bc8b98071187d01b609d803f18fe033401fc085000e010c09d801304f605dc07d803f01320a14081801700da03443a890470156053a036cc39188230dc3718c34807f03ec0098085000e010c09d803f050a03fc00bc285035e017c00b848d00d903ee0098085000e010c09d81af02a205bc33c800101f61a4c610416f8026021400380430276053428c804f0aaa310c11f8c36829b04ec110819517b903fe07f80d1188650dc62040ff8e9e1d443fa9047029a45546204085808604ec009846f048606ac04280ff0d5e05bc0bb8c6d0e2230e20bbc409001105d69878575094505be003813b0442463c5f7850917d103fe0428013035604ec004840918de50dc636408582de010c0038009027606bc0a8801301fe06ac0428043000e002409d867900261ed43ac80d1081230e20b7c007008606bc0a8813b02de31440b8c23f18b105be02784950f521ed48f0875924a249546328519056a2fc2021c0a70026010c0048da522e61eac37e9057081236aa0abc27f0f561f5c3da40e7821e05d46e54099984e30bc0c98c288087029c0ab8042810b0ff420d84708087004c0d5813b0012102460a403f985e50dc61840098026001c01f8009008604ec04c8c4b1c4a1c040428e2f050645cca298e1f0206034c6e94085800e010c09d80090132312c01f82a7035e0a3433c800102a237dc0678299080e4d5c0428e2881330024021803f01ce0264153816f0026067402480071baa3a0c0c58cd882df02640abc013026b0a5412184ea81cf00fc00480430132115c00381af002619e40008151019e)))) (q (q (ReplayFast.packedGroup 6 0x9e56b8b210bf22c92010caf3012e1752004c6650042002401782a71d06009c002800b035e0a14237804f00da045c23588f500c901d6578888515c901b63328021001200bc1538e83004e00143b1806d06a61ea48bf8075151901b60048005004200bc33282a71d0611bc2cd8146809f19940108009005e0a9c7418027000a1d8c0d78285045e01b408b813711ea013c1a987b50eb206da036c009005e0084002876306a600bc00280790cca0a9c741802700d901e60d78285054e05848ca804f0e8e3ec40bc88f480db00bc00287630f5245fc03680758f0a29aa036c00515190196036806501ad01b6357809d016e239c0a5404f850a058426685b90e8d01361428161099a154c3a34027850a01340f592ff27a205b2004c005000e013c0048027004203cc03c807504fa1d8c2288ed90a860edc23b87ab23063bec2d5846b0f6a1d640048a5500da0c8c567904b0a7e133491d929d02ca047c02d81f5037101b60368add04b251245458ec9159d01e6013922080eb01d43b14027800a001c0138009026e29c2013c021035e1d8c013800900ea03cc56f827d0f66513203ac4510012013c13e945315a5013e013800915bd009e00280070042009c0278009051a156c036c1af0ec629541a987ab0dfa45e49d6404f8042009c1b78006804f008400380270012001c0cb800d009611445698add14aa12543da875901a22a2c0128ace804f002409b8a7100420034025845100122b4c24a87a922fe4784006804b08a200243c28ad515a62b3c15a8a8a8043029c004c0270012013c191802103f2001c002801d0ec601b4064840b06a64cfc00b406d80120c8c00280070ec6114421284770f561ed437e875920ae01ac2058e0e809f001400387630012013c064840b1585013e0fc8009000e001400e8aca804300240278323000a008452e8a5700e245ca027c0050042294a00ec2a90d3e3c0c146819705da181400e4027800a4884010c005026e0024205800d0096001c4ad800708a2008402780c9004d013e0118acb08a22a0c23b87b50eb201ac9ac8af10172132c54e402188a209e4004869f002a29bc04080211575009e1658b0480130014003800900f201d4036846b0ab60a3426090e90b86009c58b917315921ed41db82270eb20af4027407580ea001c01387630272021637e942a80f3488403ac05300db00340258451004e0d4c3d487b523c21d640358ac9000e2bbc01fcb1716160ad454d402b81721f42013c00500ea009c03680090056001c87485ab0ec6156c146824304f207441a9824f0f561eb437e87330d8e081431e81590bd2071c411808904ce4eb4529402b800e0024013800d00961144121827900ea01b4237835303a21ea43d582930dfa1df4011803f0886008c138828d022e07e40a9802b14ae2b9c57280a50a8202243df91a0805706bc767828d0552045c06d81190962032c015403f874247841298251157e2b0419780db0e6202e485f83d506fd00ae2dc868100fe406a013c005007e0d4c3d487ab0f6a1ccc3ac8075000e4954127824304f2002414680270ab643a42d5820502b207140d7802a804f47840158451004e01ac03c81ab16222ba415a8a9480f3295c52e82b5149d01d609b806d800a48840298009244201b4006804b04860a3c03a8a771dfe0d4c04487ab0f5a1df436385910e2a29e203ac6490eae1e0403c406d800e0034025800924420166228824304f20d4c1a587ad05220a5414986c714f629cc9cc8a6b0bd201642594069844e3ec2012c5030049016691a93f90c61014e4ad8006808b0a540e8400d8016001a004c007001a0014005804b0a1200244ad8044801300140048007001a002c0258509008b11441658b0a801301140068005000e002c02580c90a120a045328b21001200f423583530f56055c37e91830526048c338919d008602242a185ab214a05a47f6400981921424004404f80d62bba022c00d000a001c005804b000a1424564400990a20022006c007000a2cd40228005001611bc04e85e900960d4c3d686c7273200340028669036a2c8c58c80db065e02e43c182e508122bfa006c045009e06bc12180050016012c1a98ecf08de02742f487ad0d8e18f42d593990f561bf413c81d1052604dc2358a6715e22c8c09190a50c3202240dc85530019013e0028aca808b001459a80050016012c13c81d1052a00f2012d27703060092021caef0a122bc201fc763000d0076235801c807b2a0c2848a80807313fc11b40358b4a2cda013c02714b500ae5648ac30fb6294a013cb0b0fb62c12010cf7b083a183c2f085ff0a0a08da009c46b016e0eb43574009852a0d4c0698104800b001422b8009000e0084013833d01461fac015810300260e149ff829508ae12e2009c4570026001c9ac847701721ea43d587b5033a45fc37e875922de4eb48b89073006a01d419986db06d6267411e80af138900ae00980050042009c19e800700121fac01e8039014e00ac1c791b11b4100f614a827b08ae04449ac84770f521eac8bf86fd22de4eb48b8803500ea0ccc36d836b0772196c4b8402b871e369a013c027005500860028009004200f42098013033a001c009833d035e054401f845708ea0a5422b87a90f5645fc37e916f025e4eb48b8805300ea00d419986db0dc20dac060838b13b500fe14a827b08ae) (q (ReplayFast.packedGroup 6 0x90c13c8649078e1d3c3a887550ea645fc39987cb0d8e04bc1038205017202f405d80e300760dac0078317091e1ba4956876b01f204341fd8063008d005600283fd0c82145c57d400b800a050c5588005002a002c013802100f6050c576827d00462ccc01e85ab1eaa2a62011c005002a050c005813714fe0a54010807b15da041c22e802712b62c24011813101723a1c08a82a7040647b2013c027028600d2013c0150016008403d81430cd604dc01b4021826e001400a8143004200d4005802f00de2a62010c005028619ac09b8663156200540a1800b022a436c0108026802b050c0028adb008a00540028aed050204dc0218a7e808b00fc00a8005001604dc5848a7f110a11743f391e115322ac400282b51629010e22e8080807f00144ad8ab0802b00145988015007e04dc0028a7f0f922bb201fc041001600541b78005052e2c2458a87210172132c54c4015800a00fc598800b000a0054599403f807e00142fc8b2e807f04dc0028b31166600fc020c005156100fe002827914fe117401f808115d900fe00581af022a0a3c0a982a703e600fc77f810100d100fe0028115051e054c0f980f715321334281805a807b3c648ce402380461c1a01bc005006a3e3c53f8aed1e122cca01ac005166100be002827d14fe2cbc576845d0482037a013c00514fe2cc45978aed163e16b425982410bea06ec10a4021800a29fc597834115d9005e9e48b1e801b160401a400b828600260028ac6800f3924002c007013200bc00484510162001c017808d006e06bc002800b002e0a9401380408013002401b8297000e00bc04681af000a026400683690bf61fe417986fd275a02248ca926c801b00dc003802f011a06bc002800b002e0a94013800c801300dc003802f011a06bc002800b002e0a940138099004200242378a6714ae12042fd857b14b500de01b827b000e02640178005011a06bc00483530f561bf40918371153d00de0028036804f0a140c6879d0e964a9478e4017800a005a003c005007a001c013403d800e0024570400d847e2b9a003c005001a001c01e8099007e0d4c02187ab008a40bc2b64045813206cc021c09906a61ed43ac80430a12102c004806b1c31010e004806b1c3500fe01f80418132114401084750f521fd4054403f813211440108009176601c423a403d801a001c01e803f01320d4c20582970bf2055c59a403f807a008404682970b0a4ea42f485690c2a293a01ec00d000e02640048b390a12102c59b4007801a00f4003809908aa11d43d487f508160e02003c03d001a102c003808d01320d4c04287a923c211542fc803e807b00f404c83530f6a1d640048186807b0034003809906a61ea48f0808501321144003808d00122c3c58d82b5153d00de010800914d10036004800d007a00dc22a84750f521eac3da87f50dfa1d64020809920ae03ac81784ae80830084006803708aa11d43d591830f521fd401e81a906d2026201ec00d006e115423a87ab0dfa00f482b808d000e0a5c9d481570ad249dc67a403d806e0034046800701320a5c9d4856924ee010a01bc00d00420024041400d806e003404c815d007a013c574403d82ba008452b400d801a001c8748149011a06bc004846f0d5a190c9f6928c802f0084910400d80420234006803d0096114423a87a90f561fd437e918300820da40038297275215a40229277002e06a2022c043009e055c67a404380422d840648b6680830084004806d07cd00f601b845508ea1ea43fa82970b0a4ea42f4856901320da40108009007a0d140278a56807b02340f18191053e001c91a828d035e1a3425885b9039201040e240378042019404c4027847e2b52011d183110900860028027022a02340038099026e008c0108297006e29c479281a314e617ec1af82f2806f02640108f09011a04540038023007a046c8c180371e4a068c03a4037806e2b7a010c08d000e008c04c8137022a00245708a851e4a068c010403d800e008c09b80090c162b8453884e715a9008e09b8023007a102c04c81cf01320574003808d0086032457492831529010e04c8007011a06cc9418a9c807b008c04c8009167203242058b248047001c04c808d026e0dbc01e8023047e29e2011c007011a0dbc04c8137007a0574228802308ee1ea485084e715cd00f6228808d00122a1404b827901024d6457980b909962a7a013c00500b2009c04c8451007a014c0218b0b0f222cd2021c5ef0b0900f60468007026e06bc1458099022a00245708b39014a0424285402780b202340038137013200f4022829d1e12010c14f8027088a4294093818f1e09009e0fc8009004e032403c4059800a01641478663022a02340038099035e04dc05280670f520d52033c08d00121fd41c090db00ce29c2052c08d00122b84542877b021e2bca02cc00501320164022828f026e014c77f8089001211bc35685f927ae2a0458b8b0b0a861d32022c009166e011404c4059801211bc3568059014a026202cc00908de1ab42bf81f927ae13642f185a1011a2cdc003809903b60162022c13704f2011454240a58afe07e4a0183530f521fd4003808d035e075c14f83808133001c0028762811b0014046816703022b02046c00500122b32042c00908de073203cc43d166901b600480050cd6020a032c009164a29a4027c08520ad) (ReplayFast.packedGroup 6 0x2ac0648139018f15341a8877f0fde221204dc13f013502d622f80a4813b0a9c05a4013818e02f406380350646008c04e809f0bd218640c98119214a08741a480f90866089c00941938b624f720c8c65d0cb601e207ac119032202f407a80f88323008c03b835d0179063644287ef0efe15341c493af065e1fc4365811122e20ef43e6418b850a07bc2e0820e8313153438d86de8127059406a9160810f06c404980870672161a0c3c2971d8d057e0af8650830302ac2b880cc82f303b40198040819f29440a280ce826b00d42a6813482ef182434241738146100a011c09f004609040a74023804607ac01d81730d4601020b9c03b028e3e8c004416d80661aba04dc28504ea09b4227809b02d905c637586f5284d00be3578157005d05be2a6809882db0964789416b81860b84087878501dd05a617a853720050086170802082cf0b8405b4005800a20320b2c005246d00ce002803282c70014309402d800a00b20aec0052661056e00292fa82b300149704157800a48520aac00525d1054e002892082a30014737414f800a2bb20a6c0051b69052e0028e5e8293001471e4139800a2f4a09bc0051c7504d60028b08826300146c0412f800a2eb2096c0051b8d049e0028dfe824b00146fa4123800a384a08dc0051c2904660028b1e822b001471b410f800a354a086c005189104260028b4c820b001461e4101800a30aa07fc00518ed03f60028d2081f700146eb40f9800a2b6a07bc0051bc503ce0028de481e300146f340ef800a34ba076c0051ab903ae0028c0281cf00146a340e5800a3502071c0051a9503860028d5a81bf001467c40d9800a32d206bc0051989034e0028cfc819f00145bd40cd800a2f52065c005176d03260028bbc818b00145cf40c1800a2f4205ec00514c502ee0028cfe816f00145b140b3800a338a058c00519a902be0028cfa815b001472340ab800a2f1a054c0051c09029e0028cec814b001458a409f800a2cba04cc0051b31025e0028b8e812300146d6408d800a36ca042c00518bd020e0028dda8103001463c407f800a38b203dc00518f501e60028e6280ef00145994075800a36da039c0051abd01c60028e2a80df001457d406d800a3742034c0051b19019e0028d3c8037060c00d927700ca096494f401b8036027c005401b8036096426580671d92141a033c0d90995006e93b84cb030606bc14f801b018a04fc0af81f102a609d48d990dd11d5006e00d9263253201fc0b190dd09a20692032c1af257e4682031c3e50a5d010e0028aed047a2b6a005c00b0d4607b42cd403b800a2a6200cc005007605140198019027600ac6f28e5917a631e402185471c25010e00280331b6a05ac67e402b800a04ec00c8145007600ac0218b9f1bbe30ac6e382650f0a348498f80e90e0e13341579183208e4a7436f919f037e4e9c0b18dd70b560edc04a805b023e07d401440438056051409d8063000a09f45e68b4d00862eb2031c00502760514015803b00c608f422c4063800a4bec4908053187a079c829840b18d1014e13e865b20e63d2c276805d0e9e1d442a2854d0dfa3cc407881fb0c0201dc04886b30db500de0028c18805700140a2802b006d011e10f812c8057001400c803b028a011c0b58b63000a00ec0a2813b0032183c023816b009e0a8c029902f19f22fac057870708ba00aa029c05300b300145f5404f800a323a023c005007605145c780052362102c6d4403f800a344a00cc005028a00cc00c8e591cc604ec63c804f1b6a33f41108d5c803300140a2813b003200fc0238de6807f0014998803f248e01640aa8063274610fa031c0051cb6151c70a403f800a2f345ea8b4d0f922eb200cc005003200de69080e9044232d200cc005007e00dc5a68019017202bc5bd4037800a4cc4923805900c6088401b8cfe80c700147b78d5e80b3001477b8c7a807f00149989237171e36dc01f8c1880a746ec2c7404f800a379401085891c2500de13d803701c9011e0028ddf18563c246e34037800a40bc3838c8f015e02e401b403fa48e4f7a01ec0051cd21f0a01dc005007600fc002803b007a05145e88d5b027631dc2a38e111b66088467d403b800a00f401d8243009e05145e680471cb1013e002803b009e05145e98d5d027631e43f08e131b6a088467e404f807a051409d85b30486013c8cd87ed0f1a1b1c2678ee7000a090c8cd87f30eb241cc624840918d1013e002850f1699011e8cd87f30eb241cc09d8c70807b001401e80050076013c0028047000a05145cf80ad000a348414a845d0fc2371c0748221004e4d74022404f828a3792023c1451bbd011614a827b20e60f1c039874e807f051472b403d828a378a01dc005028a00ca01bc4490fa100be00285670395009e002822a8047001456d8243165d0086002924a802f001456d80171661003e0028ca08017002c02583ff02860014004813714fe00845998463001e2cc456d8b2f0b66090c13c803f16121534050858b0ad22a6431d927715d90086007800516622b6c59785b30016012c12e851b15d9003e002800906de04dc56d8b2f14fe09e4121800f000a2ccc58a84610e49003e0028b1515b62cbc1218b090016012c1d08389001e0fd458f85b5220d003e00281150516054c0f2813714fe2b6c597884b089606bc005804b023a16ac2338461052a))) (q (ReplayFast.packedGroup 6 0x256297801724a502260a18002808344b48a280412131005e00b8521091201a200bc4d70342005c04484d50a464b1c038c07122450226243800309a2135c291839d287a00cc1f192c709aa134c2908097012a1abc0444097842603f204ac0e10b6605e2018c03126aa4d3a044d09d225e01048a3405d80624d5426440178a46135c2688089002e50f404a805d01cd005e29180170a42006c04ac1450113148c02e80171606148c04a838509aa13441b1805d0112000c0a18a5d0b263aaa04ac52300ba0254001803301590256291805d028a13442698b1909124bba047d123212200548a84087811e021c02d805520ed023e87d9075002a4412043d071006a43f2035d0cb00b6431201dc06b0076011c840406ba112016c88d405f801e017c027400780fa01ac015802502ba021405680070106491c9ef8165000e4a0c053407f81e2121405d406b890a029a012c003006601ac01280190002030c027406b806600fc0128019090a003a015c003019e01fc142802b00d6019c0b085b7012d019e033800e80ff000c062807f010e090c1ff80c0810f000c019802b018a01fc01281810d56033c05b8221212d00ae04b8003006604e403e8109005602dc06080cf05c2143c062406b8156000c0198139019e022405180c7019100ae001812f019e025c01588010eb201ac0b380c4805702ac0159043019900ae00180330272033c1ff802b0002025a03fc1f9003101f609d800280ef0f642014071a122010489d401b803604da037c1010f0a04b2031c1832826018c27d84f90c29004e009808c80db020c11e80a880d30034357401180220b7a00dc06900da006c093806f050a0904149827d055a000c9ae8751022a1c7c0649047013101be07d85b30a35006e034806d013219ac00d80b280db00340a4406995520514072406783d60a1413781af03ba4c9c14f84dd03850196077810f01d60994067406185fe0bc200ac311002901761c6801480b70c3c00a4055861a0052026c30b0029011e184801480870c1c00a4041860a005201ec303002900ee1808014806b0c4c00a40298a2e0052012c3ff04b9007600793b9007d005e1c98014801b00cc001400b8282033c005813b01d5002e01986ab02f200fc1b08eed03f200cc8f780e700160254006919f25ca16ac2a18217076e047c02d86b903de07d40b580290e0e4e9c1bc400d8fce45fc1ff816a80170a5413e815901ca019469f4009801a012a001c00900060104005803a802b00540a28abd002e005400e81451601007600a8143054e005400e806100850076012804d007a1d4401a8067154e06bc547801d15a246540b08089085a45da00ec01500d6007201ec025006a01340339183233e16ac69f854310622a9c53a8af7003e45fc3a7856b151e05f4568401f88c20a5402387d0802f019c547801f00ba0094034806700de005c37d874f0fce41cc57f8aa70cee3cc48cf8089040201b200bc07102520a5c34180150fea4e8c9ef8d390ad24a0c00b805500fa0fdc01e406f80e2118c00a80770e9e45fc3fa87d1081a4f7c05c85e90ad2460400b8535007a1cfc037407780e2019c00a9073154e0a3439f855b250606bc0e281611b7d01c60338abc80df019c553401f803e009402ec1430029007e00f8067006a017400b8aa700362af202ec29700ce2bd4553854d1d560174044823d00db100c568403580ce2bfa00fc015003e00d4034c06714ea013609e8014806b00f40338035002e2af4941804c806b00f400a85350069013614f8f9f030601343a787f523e210341348efc80cf051400ac06f009200cc03f806d00d2005c0a0806700ee017c00a406d80d201c40338087047a01b417080b0810f04ec019807f021a0a54033811300a6163c142806c80ef00cc01e807f009201a409d8141021a009414a87c300da0a1402f82e102a2163a038c141004901369288d1c807b2bf40a28070803f050c01286a50c5e19ac021801f028a00f437d87f5201e2bda01ed17115f200f2021c145154d00f657f8ad127aa2bf201ac143004b032c0a28a5880471e54106401d828a005c00e8abd151e4a0c0c19277160215dc19f83e4803b051453a401795c60514092401587fe00aa009c009027600f40a080968007051c02080150012000c06d8013004a00ea001c015017a09ec001802300ee02d40c385e90e96005a00ac0410006027c0a780bd01a21d4c363875123061bf413d8023003a0a14021804b014a0fd408c9351024200d41fe801500de0e8c2d583c1071a43a46a2813321f5010e95985ab0426058401d401d800602f404f814f01f21e8408c80d10ea61b1c011801d05f61024037401d8bea04aa00bc07701f2000c04f81bd01e9000e0018041028e02f413d801700ee007402180b50e4a029200ec03b050a002400e803502c21d1c1f785b6803b045c1528285035e23d433185cd1d0639fc10e803b035e0a140b0850307ae1d1a00bc14f052609ec00e8035009a0ab43a8918308163a8400b404d806a010c01d84030012022402681351d550076193801c8007051c02080090076132c0c19265000501960c6808e809b01340b0818a800305140ee8665054e3a0c32c81af03b200040818285010e026c0c291ed00ca022409f80a701a60624059413f83ba19941538e830cb20004081828523da019404485750aba) (q (ReplayFast.packedGroup 6 0x340008041003d00060018005001e003400d80190002001c00b8022800f000c0058011000d000600c800f0036002400880190036003c002801300060004004808f0a6e08dc0068011002a021c0128aef0c6a00848934025844a0044043400980020064009804b0006001400780248003004c002800f001a0064014800900820254000401d801e006400e9431270e002a011d14922ba011c84f402180b6015484a4007800e453c84980472279007e0028020802b007c0358015006a430a010c0270042008c0239094804f454489d804d2121009618d8007057e008e0218020803b006400d8011803a481c24d8010800f001c84380352271008689f80352111007e834906700aa41aa00bc4fd002d000625e8000803b3b94000401b880a000200cc3f90001004e0a28000801f103c000400d88220002005c00b001a423c02a9092801b005402d914e8017449483f80352241001e021804d211d001624480008007121c000c0570016001c000800d005601f40ad800302ae054c07680eb00a603f2001c04f007e00140308033003a1da2000c007001600340008013005601f40ad800b000e00040ab8153000601f4006814b01fe014c07b4003800e0014001800b00020064233816d054e1a642f48033003a0034007812301e6034c254817b092d003e03e81530056003c3e18082801f00ac03e81530016055c00787c30201003e03e815b0056014c9ae80448003000c002801d0002003a003c00b004a007c01181f900fe008c0018025004200ac0068007007a006c051848500cd008e01c8002803f013c00e80228017007400583ff003e013c011d413007d007e0018019003a008c007c749001d002e1ff800b0006007c00e80190e9200fa005c003003e01f4005805f01d5002e0018019003e012400282a7000600743a48eed00ca002c08787851a4e102c22e8709044e038c8e5943307520f8200fc00f003e013c011c00304e60004002401d803a13fc011802d005e060c294802702fe013a013c023005a00740178183004d005e29780170a4d00be016800f007e015c0314023805a000c02b802f004600640078485007d00be0168003003a13fc14f818f0306104c295864d246a057c027402d803a00b4017819f006e019401d8031217900ee0178037005a000c0b6805700160062018c02d006e0194002803b054e00740178017001a479c83690c121920144018805d21ae016486a406580fa03ac0778107021d01668de855f0d2e19147e6403b805a00fa01bc02f002e00b40028033007d00be027802d80060014006802d0282000400f83ff07ea00ba019c00307fe05b4019402d803a45040068057005600dc1ff83f5005e00b40a6403780ae00ac0018019006e00b6001807702e605ba00ec02d003a000c00680571ece009435580590a4a06840318169007e0a7c061817709e2042c06e803a80b3009403e804f0176003c93f8058805b007402b8025005a018c00792f91f75018e00184850073008c00c402d80ae000c00e802300320074001804f018600fa00ec039005a003400e801280c301f4031401d805a007201cc02d00060ffc02b801d003100de006814c805b00b4002807d0006047401b803900020184031c06501c209040774061800600040b682a708ce00cc04c84c3009d00e6001803702da0474002801f0066005c0134037823a000c1ff8019000a000c00082a7009e005c28e800b1a4e0272019c2a702e9009e057800302da003406980d9004e417c822401f8032000a002c02104fa01f4001800d0d56001401f80d502ca003c03a80370142150c0b7943d02c2055488740058072008403e8003003e01ec05d807302260504170802b01e20014029401f80c200cc010807d0006007c042805901d60504170802b02023e6c1ff80fe803f00e4010800d0322000c089801f014e039c0a082e1005601b40298082803f044c13e93c30ff21ffc1dc870d0006007c04b4061804200e403e8003020a02a408d93c301ae03bc0a082e10056491c0964033806604c4024c00301ae017c07740338092000c0198091021e017e0a082e1003100ce010827d00be01842fd803280c301f4001807b04ca025a02fc0490006017c002807505c201ca02fc23d009201f400183690ffe1c34784806f01d60b8401b404981be01f405d8f0900b100860168179001a01e4010807d001a02040568003029a1e8c8be402184f6003405680030ae2053407684f30042034a01cc07d02b900ce3d28186805b015c015402387fa0ffc01180690046122c030402380e205141ff802907ea008a014c52f002e00e2011c3ff004600b401480630119008e038803307fe01248c780230126458ca09805f02c501c61fc800280c30fe41fa83ff00c201f402b81470066008c1e8821900e250a410983eb0f2a00ea038c1632172435c0b8909c80c30fe41ff80688073010401c852680af050404440418a5e005c8db402387f2008c1ff800300660fd42b38f5d0d51008e1fc918f07fe0fd400180330ace01240f5805f018615e40b280d5007e01041428022807700ec038403d85061dc43f787cb0efe1f9c8f087f50a9a196c088832f27860e242b8845f0312469c0e98423275e1cc42cb837d011600f41e98057017e1db403040998e8a005c297404588c20112009c14d002603a204bc1410055) (ReplayFast.packedGroup 0 0x3000217a400e800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38011 : (runProg 6 (evenMask 217) (s38011,get4 s38011 0) p38011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h32 h46 h56 h64 h76 h80 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u32 (R u24 Z1210 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1216 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1219 24) 32) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38011 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,Z6594,(R u1 Z3 1)⟩,⟨Z1323,(R Z4639 u103 103),Z1323,Z1323⟩,⟨(R u108 Z2279 108),(R Z5216 u22 22),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3023,Z5677,Z3023,Z3023⟩⟩,⟨⟨(R u65 Z226 65),(R Z4159 u103 103),(R (R Z6847 u64 64) u68 68),(R u65 Z226 65)⟩,⟨(R u29 Z1507 29),(R Z4781 u8 8),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u108 Z2473 108),Z5312,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3209,(R (R Z5964 u68 68) u74 74),Z3209,Z3209⟩⟩,⟨⟨Z528,(R Z4303 u20 20),(R Z7697 u92 92),Z528⟩,⟨Z1819,(R Z4867 u8 8),Z1819,Z1819⟩,⟨(R u113 Z2612 113),(R Z5415 u20 20),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3456,Z6156,Z3456,Z3456⟩⟩,⟨⟨(R Z960 u20 20),Z4424,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2001,(R Z5101 u22 22),Z2001,Z2001⟩,⟨(R Z2839 u103 103),(R Z5527 u23 23),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3677,(R Z6408 u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3992 u8 8) u22 22),(R Z6628 u64 64),(R u65 Z27 65)⟩,⟨Z1368,Z4676,Z1368,Z1368⟩,⟨(R u109 Z2315 109),Z5235,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,Z5760,Z3044,Z3044⟩⟩,⟨⟨Z288,(R Z4197 u23 23),Z6951,Z288⟩,⟨(R u93 Z1591 93),(R (R (R Z4799 u8 8) u22 22) u23 23),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),(R (R Z5335 u20 20) u23 23),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3293,(R Z6006 u68 68),Z3293,Z3293⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4334 u22 22),Z7746,(R (R Z694 u16 16) u46 46)⟩,⟨Z1850,(R Z4886 u8 8),Z1850,Z1850⟩,⟨Z2669,(R Z5438 u22 22),Z2669,Z2669⟩,⟨Z3501,(R Z6214 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4464,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5124,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2928 113),(R (R Z5559 u23 23) u103 103),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3738,Z6444,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4020 u8 8) u103 103),Z6682,(R u65 Z67 65)⟩,⟨(R u32 Z1420 32),Z4724,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u109 Z2360 109),Z5256,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z5823 u103 103),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4235,(R (R (R Z7352 u64 64) u75 75) u92 92),(R (R Z323 u8 8) u23 23)⟩,⟨Z1712,(R (R (R Z4818 u8 8) u23 23) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R Z5356 u20 20),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3327,(R Z6034 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4363 u22 22),Z7789,(R u80 (R u76 Z814 76) 80)⟩,⟨Z1931,Z5060,Z1931,Z1931⟩,⟨Z2731,(R Z5476 u22 22),Z2731,Z2731⟩,⟨Z3585,(R Z6270 u75 75),Z3585,Z3585⟩⟩,⟨⟨Z1140,Z4503,Z1140,Z1140⟩,⟨Z2156,Z5163,Z2156,Z2156⟩,⟨Z2976,Z5589,Z2976,Z2976⟩,⟨Z3794,(R Z6528 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R Z6711 u64 64),(R u65 Z127 65)⟩,⟨(R u93 Z1489 93),(R Z4762 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2397 45),(R Z5289 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z5867,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4262 u20 20),(R Z7538 u64 64),(R (R Z402 u68 68) u88 88)⟩,⟨Z1763,(R Z4837 u8 8),Z1763,Z1763⟩,⟨(R u113 Z2557 113),(R Z5384 u20 20),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3382,Z6090,Z3382,Z3382⟩⟩,⟨⟨Z920,(R Z4399 u23 23),(R Z7839 u64 64),Z920⟩,⟨Z1972,(R Z5081 u20 20),Z1972,Z1972⟩,⟨(R Z2783 u120 120),(R Z5506 u22 22),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3635,Z6368,Z3635,Z3635⟩⟩,⟨⟨(R Z1199 u88 88),Z4588,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2212 u44 44),(R Z5198 u20 20),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2995,Z5640,Z2995,Z2995⟩,⟨Z3861,Z6562,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3954,(R Z6600 u64 64),(R u1 Z11 1)⟩,⟨Z1342,(R Z4647 u103 103),Z1342,Z1342⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5221 u22 22),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3029,(R Z5685 u103 103),Z3029,Z3029⟩⟩,⟨⟨Z247,Z4169,(R (R Z6855 u64 64) u68 68),Z247⟩,⟨(R u93 Z1533 93),(R (R (R Z4785 u8 8) u20 20) u23 23),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z5317 u20 20) u22 22),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨(R Z3235 u64 64),(R Z5978 u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4311 u20 20),(R (R Z7711 u64 64) u92 92),(R Z533 u12 12)⟩,⟨Z1825,(R Z4871 u8 8),Z1825,Z1825⟩,⟨(R u113 Z2616 113),(R (R Z5419 u22 22) u23 23),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,(R Z6178 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z970,Z4436,Z970,Z970⟩,⟨(R u56 Z2033 56),(R (R Z5107 u23 23) u103 103),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2846 56),(R Z5542 u23 23),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3707,Z6416,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3999 u8 8),Z6660,(R u65 Z34 65)⟩,⟨Z1382,Z4688,Z1382,Z1382⟩,⟨(R u109 Z2319 109),Z5240,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3049,Z5776,Z3049,Z3049⟩⟩,⟨⟨Z292,Z4204,(R Z7151 u64 64),Z292⟩,⟨(R u93 Z1595 93),(R (R Z4804 u8 8) u22 22),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2513 113),(R Z5340 u20 20),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3313 u96 96),(R Z6012 u68 68),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z724,(R Z4341 u22 22),Z7761,Z724⟩,⟨(R u108 Z1858 108),(R Z4891 u8 8),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2676 u120 120),(R (R Z5446 u22 22) u103 103),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3517,(R Z6222 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4476,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨(R u45 Z2084 45),(R Z5130 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,(R Z5567 u23 23),Z2942,Z2942⟩,⟨Z3758,(R Z6496 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z88,(R Z4028 u8 8),(R Z6688 u64 64),Z88⟩,⟨(R u29 Z1469 29),Z4731,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2364 109),Z5272,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3083,(R Z5831 u103 103),Z3083,Z3083⟩⟩,⟨⟨Z340,Z4246,(R (R Z7369 u64 64) u75 75),Z340⟩,⟨Z1734,(R (R Z4823 u8 8) u23 23),Z1734,Z1734⟩,⟨(R u49 Z2529 49),(R Z5361 u20 20),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3335,Z6050,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4368 u22 22),(R Z7796 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1940,(R Z5065 u103 103),Z1940,Z1940⟩,⟨(R u56 Z2745 56),(R (R Z5486 u22 22) u103 103),(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3595,(R Z6280 u75 75),Z3595,Z3595⟩⟩,⟨⟨(R Z1145 u88 88),Z4511,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2161 u46 46),(R Z5170 u103 103),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2983,Z5595,Z2983,Z2983⟩,⟨Z3827,Z6534,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4130 u22 22),(R (R Z6771 u68 68) u75 75),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1493 93),(R Z4767 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z5293,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z5883,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4266 u20 20),Z7543,(R u65 Z452 65)⟩,⟨Z1782,(R Z4842 u8 8),Z1782,Z1782⟩,⟨(R u49 Z2578 49),(R Z5389 u20 20),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3412,(R Z6100 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z924,(R Z4404 u23 23),Z7846,Z924⟩,⟨Z1976,(R Z5087 u20 20),Z1976,Z1976⟩,⟨Z2787,(R (R Z5513 u23 23) u103 103),Z2787,Z2787⟩,⟨Z3642,Z6372,Z3642,Z3642⟩⟩,⟨⟨Z1278,Z4600,Z1278,Z1278⟩,⟨(R u108 Z2221 108),(R Z5202 u20 20),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2999,Z5650,Z2999,Z2999⟩,⟨Z3874,(R Z6567 u64 64),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3983 u8 8),Z6612,(R u65 Z19 65)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4655,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5226 u23 23),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3033,Z5699,Z3033,Z3033⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4180,(R (R Z6862 u64 64) u68 68),(R (R Z270 u8 8) u22 22)⟩,⟨Z1553,(R (R Z4790 u8 8) u20 20),Z1553,Z1553⟩,⟨(R u49 Z2494 49),(R (R Z5324 u20 20) u22 22),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3246,(R Z5990 u68 68),Z3246,Z3246⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4316 u22 22) u23 23),(R (R Z7731 u64 64) u92 92),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1834,(R (R Z4876 u8 8) u103 103),Z1834,Z1834⟩,⟨(R u56 Z2633 56),(R (R Z5425 u22 22) u23 23),(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3488,(R (R Z6192 u74 74) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z980,Z4447,Z980,Z980⟩,⟨Z2041,(R Z5112 u23 23),Z2041,Z2041⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z5549 u23 23),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,⟨Z3715,Z6428,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4009 u8 8),Z6668,(R u1 Z38 1)⟩,⟨(R (R Z1407 u75 75) u92 92),Z4699,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2323 109),Z5246,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3054,Z5787,Z3054,Z3054⟩⟩,⟨⟨Z296,Z4216,(R (R Z7256 u64 64) u74 74),Z296⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4808 u8 8) u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z5345 u20 20),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,(R Z6019 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z750,(R Z4348 u22 22),(R Z7768 u64 64),Z750⟩,⟨(R u45 Z1886 45),(R Z4896 u8 8),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2680 u120 120),(R Z5451 u22 22),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3555,(R Z6238 u75 75),Z3555,Z3555⟩⟩,⟨⟨(R u93 Z1076 93),Z4488,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2116 109),Z5136,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2958,(R Z5575 u23 23),Z2958,Z2958⟩,⟨Z3762,(R Z6510 u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4037 u8 8),Z6696,(R u1 Z92 1)⟩,⟨(R u29 Z1475 29),(R (R Z4753 u8 8) u22 22),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),(R Z5277 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u108 Z3090 108),Z5845,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z349 u103 103),Z4252,(R (R Z7387 u64 64) u75 75),(R Z349 u103 103)⟩,⟨Z1749,(R Z4828 u8 8),Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z5375 u20 20),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3351,Z6068,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4374 u23 23),(R Z7807 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1948 u46 46),Z5071,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2769,(R Z5493 u22 22),Z2769,Z2769⟩,⟨Z3615,(R (R Z6290 u64 64) u75 75),Z3615,Z3615⟩⟩,⟨⟨Z1187,Z4564,Z1187,Z1187⟩,⟨Z2189,Z5184,Z2189,Z2189⟩,⟨Z2987,Z5612,Z2987,Z2987⟩,⟨Z3843,Z6546,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z4135 u23 23),(R (R Z6829 u68 68) u92 92),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1497 93),(R Z4771 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5298,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨(R (R Z3182 u46 46) u64 64),Z5935,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z476,(R Z4279 u20 20),Z7588,Z476⟩,⟨Z1789,(R Z4847 u8 8),Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R (R Z5395 u20 20) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3422,Z6118,Z3422,Z3422⟩⟩,⟨⟨Z929,(R Z4413 u23 23),Z929,Z929⟩,⟨Z1989,(R Z5092 u22 22),Z1989,Z1989⟩,⟨(R u56 Z2795 56),(R Z5518 u23 23),(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨Z3649,Z6386,Z3649,Z3649⟩⟩,⟨⟨(R u93 Z1292 93),Z4604,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2270 108),(R Z5207 u20 20),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3006,(R Z5664 u103 103),Z3006,Z3006⟩,⟨Z3878,Z6578,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3988 u8 8) u20 20),Z6620,(R u65 Z23 65)⟩,⟨Z1360,Z4668,Z1360,Z1360⟩,⟨(R u45 Z2303 45),(R Z5230 u23 23),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3038,Z5706,Z3038,Z3038⟩⟩,⟨⟨Z283,Z4188,(R (R Z6880 u64 64) u68 68),Z283⟩,⟨(R u29 Z1565 29),(R (R Z4794 u8 8) u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),(R (R Z5330 u20 20) u23 23),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3260,(R Z5995 u68 68),Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4324 u22 22),Z7739,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1845,(R (R Z4881 u8 8) u103 103),Z1845,Z1845⟩,⟨(R Z2652 u20 20),(R (R Z5430 u22 22) u23 23),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3495,(R Z6202 u74 74),Z3495,Z3495⟩⟩,⟨⟨Z985,Z4459,Z985,Z985⟩,⟨Z2069,Z5118,Z2069,Z2069⟩,⟨Z2893,(R Z5554 u23 23),Z2893,Z2893⟩,⟨Z3724,Z6436,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4015 u8 8),Z6676,(R u1 Z42 1)⟩,⟨(R (R Z1411 u75 75) u92 92),Z4704,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2328 109),Z5251,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3073 u44 44) u64 64),Z5802,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z300,Z4228,(R (R Z7291 u64 64) u74 74),Z300⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4813 u8 8) u23 23),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z5350 u20 20),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3321,(R (R Z6026 u64 64) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z805 80),(R Z4352 u22 22),Z7774,(R u80 Z805 80)⟩,⟨(R u109 Z1917 109),(R Z4903 u8 8),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2694 49),(R (R Z5465 u22 22) u103 103),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3572,(R Z6254 u75 75),Z3572,Z3572⟩⟩,⟨⟨Z1127,Z4494,Z1127,Z1127⟩,⟨Z2133,(R Z5157 u103 103),Z2133,Z2133⟩,⟨Z2968,(R Z5584 u23 23),Z2968,Z2968⟩,⟨Z3767,(R Z6520 u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4044 u8 8),Z6704,(R u1 Z102 1)⟩,⟨(R u93 Z1485 93),(R Z4758 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2393 45),Z5284,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3105,Z5855,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4257 u20 20) u23 23),Z7493,(R u80 Z381 80)⟩,⟨Z1759,(R Z4832 u8 8),Z1759,Z1759⟩,⟨(R u113 Z2553 113),(R Z5380 u20 20),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,Z6082,Z3359,Z3359⟩⟩,⟨⟨Z883,(R Z4382 u23 23),(R Z7814 u64 64),Z883⟩,⟨Z1966,(R Z5075 u20 20),Z1966,Z1966⟩,⟨Z2779,(R Z5498 u22 22),Z2779,Z2779⟩,⟨Z3619,(R Z6358 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R Z1195 u88 88),Z4580,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2207,(R (R Z5193 u20 20) u22 22),Z2207,Z2207⟩,⟨Z2991,Z5622,Z2991,Z2991⟩,⟨Z3856,Z6554,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4143,(R Z6839 u68 68),(R u1 Z201 1)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z4776 u8 8) u103 103),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5305,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3205,(R Z5951 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z481 u12 12),(R Z4295 u20 20),(R Z7688 u92 92),(R Z481 u12 12)⟩,⟨(R Z1814 u103 103),(R Z4861 u8 8),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),(R Z5403 u20 20),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3430,Z6138,Z3430,Z3430⟩⟩,⟨⟨Z934,(R Z4419 u23 23),Z934,Z934⟩,⟨Z1995,(R Z5096 u22 22),Z1995,Z1995⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z5523 u23 23),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3661,Z6396,Z3661,Z3661⟩⟩,⟨⟨Z1307,(R Z4627 u103 103),Z1307,Z1307⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5212 u22 22),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3012,Z5670,Z3012,Z3012⟩,⟨Z3882,Z6586,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3914 u22 22),Z6596,(R u1 Z4 1)⟩,⟨Z1327,(R Z4640 u103 103),Z1327,Z1327⟩,⟨(R u108 Z2280 108),(R Z5217 u22 22),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3025,(R Z5680 u103 103),Z3025,Z3025⟩⟩,⟨⟨(R u65 Z227 65),(R Z4160 u103 103),(R Z6848 u68 68),(R u65 Z227 65)⟩,⟨(R u29 Z1510 29),(R Z4782 u8 8),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R (R Z5313 u20 20) u22 22) u23 23),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3211,(R (R Z5966 u68 68) u75 75),Z3211,Z3211⟩⟩,⟨⟨Z529,(R Z4306 u20 20),(R (R Z7704 u64 64) u92 92),Z529⟩,⟨Z1821,(R (R Z4868 u8 8) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R Z5416 u20 20),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3458,Z6158,Z3458,Z3458⟩⟩,⟨⟨Z967,Z4429,Z967,Z967⟩,⟨Z2002,(R Z5102 u23 23),Z2002,Z2002⟩,⟨(R u56 Z2841 56),(R Z5529 u23 23),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3680,Z6410,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3993 u8 8) u23 23),Z6654,(R u65 Z28 65)⟩,⟨Z1369,Z4683,Z1369,Z1369⟩,⟨(R u109 Z2316 109),Z5237,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3046,(R Z5762 u103 103),Z3046,Z3046⟩⟩,⟨⟨Z289,(R Z4200 u23 23),(R Z7026 u64 64),Z289⟩,⟨(R u93 Z1592 93),(R (R Z4800 u8 8) u22 22),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),(R (R Z5337 u20 20) u23 23),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3296,(R Z6007 u68 68),Z3296,Z3296⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4336 u22 22),(R Z7747 u64 64),(R (R Z695 u16 16) u46 46)⟩,⟨(R u108 Z1852 108),(R Z4887 u8 8),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2670,(R Z5440 u22 22),Z2670,Z2670⟩,⟨Z3503,(R Z6216 u74 74),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4467,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5125,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2933 113),(R (R Z5561 u23 23) u103 103),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3739,(R Z6446 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4024 u8 8),Z6683,(R u65 Z68 65)⟩,⟨(R u32 Z1426 32),Z4727,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u109 Z2361 109),Z5257,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3079,(R Z5827 u103 103),Z3079,Z3079⟩⟩,⟨⟨Z329,Z4236,(R Z7354 u75 75),Z329⟩,⟨Z1723,(R (R Z4819 u8 8) u23 23),Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R Z5357 u20 20),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3328,(R Z6036 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4364 u22 22),Z7792,(R u80 (R u76 Z816 76) 80)⟩,⟨Z1934,Z5061,Z1934,Z1934⟩,⟨Z2734,(R Z5478 u22 22),Z2734,Z2734⟩,⟨Z3586,(R Z6272 u75 75),Z3586,Z3586⟩⟩,⟨⟨(R Z1142 u88 88),Z4504,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5164,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2978,(R Z5590 u103 103),Z2978,Z2978⟩,⟨Z3799,(R (R Z6530 u64 64) u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4126 u20 20),(R Z6712 u64 64),(R u65 Z130 65)⟩,⟨(R u93 Z1490 93),(R Z4763 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),(R Z5290 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z5868,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4263 u20 20),Z7540,(R u1 Z408 1)⟩,⟨Z1765,(R Z4839 u8 8),Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R Z5385 u20 20),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3384,Z6092,Z3384,Z3384⟩⟩,⟨⟨Z921,(R Z4400 u23 23),(R Z7841 u64 64),Z921⟩,⟨Z1973,(R Z5083 u20 20),Z1973,Z1973⟩,⟨(R Z2784 u120 120),(R Z5507 u22 22),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3637,Z6369,Z3637,Z3637⟩⟩,⟨⟨Z1200,(R Z4592 u103 103),Z1200,Z1200⟩,⟨(R u108 Z2217 108),(R Z5199 u20 20),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2996,Z5644,Z2996,Z2996⟩,⟨Z3866,Z6564,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3962,Z6606,(R u1 Z15 1)⟩,⟨Z1351,(R Z4648 u103 103),Z1351,Z1351⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5222 u23 23),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3030,Z5688,Z3030,Z3030⟩⟩,⟨⟨Z256,Z4171,(R Z6857 u68 68),Z256⟩,⟨(R u93 Z1534 93),(R (R Z4786 u8 8) u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2481 80),(R (R Z5318 u20 20) u22 22),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3242,(R Z5980 u68 68),Z3242,Z3242⟩⟩,⟨⟨(R Z534 u12 12),(R Z4312 u20 20),(R (R Z7722 u64 64) u92 92),(R Z534 u12 12)⟩,⟨Z1828,(R Z4873 u8 8),Z1828,Z1828⟩,⟨(R u113 Z2617 113),(R (R Z5422 u22 22) u23 23),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,(R Z6180 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z971,(R Z4440 u103 103),Z971,Z971⟩,⟨Z2035,(R Z5108 u23 23),Z2035,Z2035⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z5543 u23 23) u103 103),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,⟨Z3708,Z6418,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z35,(R Z4000 u8 8),Z6662,Z35⟩,⟨Z1383,Z4691,Z1383,Z1383⟩,⟨(R u109 Z2320 109),Z5242,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3050,Z5780,Z3050,Z3050⟩⟩,⟨⟨Z293,Z4206,(R Z7162 u64 64),Z293⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R (R Z4805 u8 8) u22 22) u103 103),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2514 113),(R Z5342 u20 20),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z6014 u68 68),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z741,(R Z4344 u22 22),(R Z7762 u64 64),Z741⟩,⟨(R u108 Z1861 108),(R Z4892 u8 8),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2677 u120 120),(R Z5447 u22 22),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3519,(R Z6224 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z4481 u103 103),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨(R u45 Z2090 45),Z5131,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2946,(R Z5569 u23 23),Z2946,Z2946⟩,⟨Z3759,(R Z6498 u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4029 u8 8),Z6690,(R u1 Z89 1)⟩,⟨(R u29 Z1471 29),Z4732,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2365 109),Z5274,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u108 Z3084 108),(R Z5835 u103 103),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z343,Z4247,(R Z7371 u75 75),Z343⟩,⟨Z1735,(R (R Z4824 u8 8) u23 23),Z1735,Z1735⟩,⟨(R u49 Z2530 49),(R Z5362 u20 20),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,(R Z6058 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4369 u23 23),Z7803,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1943,Z5066,Z1943,Z1943⟩,⟨(R u56 Z2746 56),(R Z5489 u22 22),(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3596,(R Z6282 u75 75),Z3596,Z3596⟩⟩,⟨⟨Z1146,Z4512,Z1146,Z1146⟩,⟨(R u108 Z2164 108),(R Z5171 u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2984,Z5596,Z2984,Z2984⟩,⟨Z3829,Z6536,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4131 u22 22),(R (R Z6773 u68 68) u75 75),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1494 93),(R (R Z4768 u8 8) u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),Z5295,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3158,(R Z5890 u75 75),Z3158,Z3158⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4268 u20 20),Z7544,(R (R Z455 u74 74) u75 75)⟩,⟨Z1783,(R Z4843 u8 8),Z1783,Z1783⟩,⟨(R u49 Z2579 49),(R (R Z5391 u20 20) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3413,(R Z6102 u74 74),Z3413,Z3413⟩⟩,⟨⟨Z925,(R Z4409 u23 23),(R Z7848 u64 64),Z925⟩,⟨Z1983,(R (R Z5088 u22 22) u23 23),Z1983,Z1983⟩,⟨(R u56 Z2789 56),(R Z5514 u23 23),(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3644,Z6378,Z3644,Z3644⟩⟩,⟨⟨(R u93 Z1281 93),Z4601,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2223 108),(R Z5203 u20 20),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3000,Z5651,Z3000,Z3000⟩,⟨Z3875,(R Z6568 u64 64),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u8 8),Z6614,(R u65 Z20 65)⟩,⟨(R (R Z1357 u74 74) u92 92),Z4656,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z5227 u23 23) u103 103),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3034,Z5700,Z3034,Z3034⟩⟩,⟨⟨Z276,Z4183,(R Z6872 u68 68),Z276⟩,⟨(R u32 (R u29 Z1554 29) 32),(R (R (R Z4791 u8 8) u20 20) u103 103),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u49 Z2497 49),(R (R Z5325 u20 20) u22 22),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3254,(R Z5991 u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4317 u22 22),(R (R Z7732 u64 64) u92 92),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1837,(R (R Z4877 u8 8) u103 103),Z1837,Z1837⟩,⟨(R u56 Z2634 56),(R (R Z5426 u22 22) u23 23),(R u56 Z2634 56),(R u56 Z2634 56)⟩,⟨Z3489,(R Z6194 u74 74),Z3489,Z3489⟩⟩,⟨⟨Z981,Z4448,Z981,Z981⟩,⟨(R u56 Z2042 56),(R Z5113 u23 23),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z5550 u23 23),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,⟨Z3716,Z6430,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4011 u8 8),(R Z6670 u64 64),(R u1 Z39 1)⟩,⟨(R Z1408 u92 92),Z4700,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2324 109),Z5248,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3056,(R Z5791 u103 103),Z3056,Z3056⟩⟩,⟨⟨Z297,(R Z4223 u103 103),(R (R Z7264 u64 64) u74 74),Z297⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4810 u8 8) u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z5346 u20 20),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3318,(R Z6020 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z759 80),(R Z4349 u22 22),Z7770,(R u80 Z759 80)⟩,⟨Z1894,(R Z4897 u8 8),Z1894,Z1894⟩,⟨Z2681,(R Z5452 u22 22),Z2681,Z2681⟩,⟨Z3564,(R Z6242 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u93 Z1077 93),Z4491,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2121 109),Z5137,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2959,(R Z5578 u23 23),Z2959,Z2959⟩,⟨Z3763,(R Z6512 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4039 u8 8),(R Z6698 u64 64),(R u1 Z99 1)⟩,⟨(R u29 Z1476 29),(R (R Z4754 u8 8) u23 23),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2384 45),Z5278,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u108 Z3092 108),Z5846,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4253 u20 20) u22 22),(R Z7390 u75 75),(R Z350 u103 103)⟩,⟨Z1751,(R Z4829 u8 8),Z1751,Z1751⟩,⟨(R u113 Z2550 113),(R Z5376 u20 20),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3352,Z6070,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4375 u23 23),Z7808,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1956,Z5072,Z1956,Z1956⟩,⟨Z2770,(R Z5494 u22 22),Z2770,Z2770⟩,⟨Z3616,(R (R Z6292 u64 64) u75 75),Z3616,Z3616⟩⟩,⟨⟨Z1190,Z4568,Z1190,Z1190⟩,⟨Z2203,Z5185,Z2203,Z2203⟩,⟨Z2988,Z5614,Z2988,Z2988⟩,⟨Z3848,Z6548,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z194,(R Z4136 u23 23),(R (R Z6830 u68 68) u92 92),Z194⟩,⟨(R u93 Z1498 93),(R Z4772 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5300,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3195,Z5939,Z3195,Z3195⟩⟩,⟨⟨Z477,(R Z4280 u20 20),Z7599,Z477⟩,⟨Z1811,(R Z4848 u8 8),Z1811,Z1811⟩,⟨(R u49 Z2589 49),(R (R Z5396 u20 20) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3424,(R Z6126 u92 92),Z3424,Z3424⟩⟩,⟨⟨Z931,(R Z4415 u23 23),Z931,Z931⟩,⟨Z1990,(R Z5093 u22 22),Z1990,Z1990⟩,⟨Z2804,(R Z5519 u23 23),Z2804,Z2804⟩,⟨Z3651,Z6390,Z3651,Z3651⟩⟩,⟨⟨(R u93 Z1293 93),Z4612,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2271 108),(R (R Z5208 u22 22) u23 23),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3008,Z5666,Z3008,Z3008⟩,⟨Z3879,Z6580,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3989 u8 8) u22 22),Z6622,(R u65 Z24 65)⟩,⟨Z1363,Z4671,Z1363,Z1363⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z5232 u23 23),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3041,Z5707,Z3041,Z3041⟩⟩,⟨⟨Z285,(R Z4192 u20 20),(R Z6881 u68 68),Z285⟩,⟨(R u29 Z1566 29),(R (R Z4796 u8 8) u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R (R Z5331 u20 20) u23 23),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3261,(R Z5996 u68 68),Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4330 u22 22),(R Z7740 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u108 Z1846 108),(R (R Z4882 u8 8) u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2662,(R Z5431 u22 22),Z2662,Z2662⟩,⟨Z3496,(R Z6204 u74 74),Z3496,Z3496⟩⟩,⟨⟨Z986,Z4460,Z986,Z986⟩,⟨Z2071,(R Z5119 u103 103),Z2071,Z2071⟩,⟨(R u49 Z2895 49),(R Z5556 u23 23),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3733,Z6438,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4016 u8 8),Z6678,(R u1 Z43 1)⟩,⟨(R Z1412 u75 75),Z4707,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2357 109),Z5252,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3074 u64 64),Z5808,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z315,Z4231,(R Z7312 u75 75),Z315⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4814 u8 8) u23 23),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R Z5351 u20 20),Z2522,Z2522⟩,⟨Z3323,(R (R Z6027 u64 64) u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4357 u22 22),(R Z7775 u64 64),(R u80 (R u76 Z808 76) 80)⟩,⟨(R Z1920 u103 103),(R Z5057 u20 20),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),(R Z5466 u22 22),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3575,(R Z6256 u75 75),Z3575,Z3575⟩⟩,⟨⟨Z1128,Z4495,Z1128,Z1128⟩,⟨Z2136,Z5159,Z2136,Z2136⟩,⟨Z2970,(R Z5585 u23 23),Z2970,Z2970⟩,⟨Z3773,(R Z6522 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4047 u8 8),(R Z6706 u64 64),(R u1 Z103 1)⟩,⟨(R u93 Z1486 93),(R Z4759 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),(R Z5285 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z5856,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z383,(R (R Z4258 u20 20) u23 23),(R Z7514 u92 92),Z383⟩,⟨Z1760,(R Z4833 u8 8),Z1760,Z1760⟩,⟨(R u113 Z2554 113),(R Z5381 u20 20),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3372,Z6084,Z3372,Z3372⟩⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R Z4383 u23 23),(R Z7816 u64 64),(R (R Z904 u20 20) u22 22)⟩,⟨Z1967,(R Z5076 u20 20),Z1967,Z1967⟩,⟨Z2780,(R Z5500 u22 22),Z2780,Z2780⟩,⟨Z3620,(R Z6360 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R Z1196 u88 88),Z4581,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2209,(R (R Z5194 u20 20) u23 23),Z2209,Z2209⟩,⟨Z2992,(R Z5627 u103 103),Z2992,Z2992⟩,⟨Z3857,Z6556,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4144,(R Z6840 u68 68),(R u1 Z206 1)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z4777 u8 8),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5306,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3206,(R Z5954 u68 68),Z3206,Z3206⟩⟩,⟨⟨(R Z483 u12 12),(R Z4296 u20 20),(R Z7689 u92 92),(R Z483 u12 12)⟩,⟨Z1815,(R Z4863 u8 8),Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R Z5409 u20 20),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3451,Z6146,Z3451,Z3451⟩⟩,⟨⟨Z936,(R Z4420 u23 23),Z936,Z936⟩,⟨Z1996,(R Z5097 u22 22),Z1996,Z1996⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z5524 u23 23) u103 103),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3671,(R Z6398 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z1317,(R Z4628 u103 103),Z1317,Z1317⟩,⟨(R u108 Z2276 108),(R Z5213 u22 22),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3018,Z5671,Z3018,Z3018⟩,⟨Z3883,Z6588,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3918 u23 23),(R Z6598 u64 64),(R u1 Z7 1)⟩,⟨Z1329,(R Z4643 u103 103),Z1329,Z1329⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5219 u22 22),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3026,(R Z5682 u103 103),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z233 65),Z4164,(R Z6850 u68 68),(R u65 Z233 65)⟩,⟨(R u93 Z1531 93),(R Z4783 u8 8),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 Z2478 108),(R (R Z5314 u20 20) u22 22),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R Z3232 u64 64),(R (R Z5968 u68 68) u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z530,(R Z4307 u20 20),(R Z7706 u92 92),Z530⟩,⟨Z1822,(R Z4869 u8 8),Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R Z5417 u20 20),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3460,Z6162,Z3460,Z3460⟩⟩,⟨⟨Z968,Z4431,Z968,Z968⟩,⟨Z2030,(R Z5103 u23 23),Z2030,Z2030⟩,⟨(R u56 Z2843 56),(R Z5530 u23 23),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3682,Z6412,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3995 u8 8) u23 23),Z6656,(R u65 Z30 65)⟩,⟨Z1370,Z4684,Z1370,Z1370⟩,⟨(R u109 Z2317 109),Z5238,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,(R Z5765 u103 103),Z3047,Z3047⟩⟩,⟨⟨Z290,Z4201,Z7029,Z290⟩,⟨(R u93 Z1593 93),(R (R Z4801 u8 8) u22 22),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),(R (R Z5338 u20 20) u23 23),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3302,(R Z6008 u68 68),Z3302,Z3302⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4338 u22 22) u103 103),Z7757,(R u80 Z712 80)⟩,⟨(R u108 Z1855 108),(R Z4888 u8 8),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2674,(R Z5441 u22 22),Z2674,Z2674⟩,⟨Z3505,(R Z6218 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4468,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R Z2082 u120 120),Z5126,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u113 Z2934 113),(R (R Z5563 u23 23) u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3741,(R Z6448 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4025 u8 8),Z6684,(R u65 Z71 65)⟩,⟨(R (R Z1437 u12 12) u20 20),Z4728,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2362 109),(R Z5269 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3080,(R Z5829 u103 103),Z3080,Z3080⟩⟩,⟨⟨Z332,Z4243,(R Z7356 u75 75),Z332⟩,⟨Z1729,(R (R Z4820 u8 8) u23 23),Z1729,Z1729⟩,⟨(R u49 Z2527 49),(R Z5358 u20 20),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3331,(R Z6038 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4365 u22 22),(R Z7793 u64 64),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1936,Z5063,Z1936,Z1936⟩,⟨(R u56 Z2736 56),(R Z5479 u22 22),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3589,(R Z6274 u75 75),Z3589,Z3589⟩⟩,⟨⟨(R Z1143 u88 88),Z4505,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5166 u103 103),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2979,Z5592,Z2979,Z2979⟩,⟨Z3800,(R (R Z6531 u64 64) u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4127 u20 20),(R Z6740 u68 68),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1491 93),(R Z4765 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),(R Z5291 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5875 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4264 u20 20),Z7541,(R u1 Z420 1)⟩,⟨Z1770,(R Z4840 u8 8),Z1770,Z1770⟩,⟨Z2575,(R Z5387 u20 20),Z2575,Z2575⟩,⟨Z3385,Z6094,Z3385,Z3385⟩⟩,⟨⟨Z922,(R Z4401 u23 23),(R Z7842 u64 64),Z922⟩,⟨Z1974,(R Z5085 u20 20),Z1974,Z1974⟩,⟨Z2785,(R Z5508 u22 22),Z2785,Z2785⟩,⟨Z3639,Z6370,Z3639,Z3639⟩⟩,⟨⟨Z1254,Z4596,Z1254,Z1254⟩,⟨(R u108 Z2218 108),(R (R Z5200 u20 20) u103 103),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2997,Z5645,Z2997,Z2997⟩,⟨Z3868,(R Z6565 u64 64),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3979 u8 8),Z6608,(R u1 Z16 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z4651,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2285 108),(R Z5223 u23 23),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3031,Z5690,Z3031,Z3031⟩⟩,⟨⟨Z265,Z4172,(R Z6859 u68 68),Z265⟩,⟨(R u93 Z1535 93),(R (R Z4787 u8 8) u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),(R (R Z5320 u20 20) u22 22),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3244,(R (R Z5986 u68 68) u92 92),Z3244,Z3244⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4313 u22 22) u23 23),(R Z7725 u92 92),(R Z536 u12 12)⟩,⟨Z1830,(R Z4874 u8 8),Z1830,Z1830⟩,⟨Z2626,(R (R (R Z5423 u22 22) u23 23) u103 103),Z2626,Z2626⟩,⟨Z3465,(R Z6182 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z972,Z4443,Z972,Z972⟩,⟨(R u56 Z2036 56),(R Z5109 u23 23),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z5546 u23 23),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,⟨Z3710,Z6420,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4003 u8 8),Z6664,(R u1 Z36 1)⟩,⟨Z1401,Z4692,Z1401,Z1401⟩,⟨(R u109 Z2321 109),Z5244,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,Z5781,Z3051,Z3051⟩⟩,⟨⟨Z294,Z4207,Z7165,Z294⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z4806 u8 8) u22 22),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u113 Z2515 113),(R Z5343 u20 20),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z6016 u68 68),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4346 u22 22),(R Z7765 u64 64),(R Z747 u16 16)⟩,⟨(R Z1867 u68 68),(R Z4893 u8 8),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2678,(R Z5448 u22 22),Z2678,Z2678⟩,⟨Z3521,(R Z6228 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z4484 u103 103),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z2110 109),Z5133,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2949,(R Z5572 u23 23),Z2949,Z2949⟩,⟨Z3760,(R Z6500 u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4031 u8 8),Z6692,(R u1 Z90 1)⟩,⟨(R u29 Z1472 29),(R Z4751 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2381,Z5275,Z2381,Z2381⟩,⟨(R u108 Z3086 108),Z5838,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z347,Z4248,(R Z7374 u75 75),Z347⟩,⟨Z1736,(R (R Z4825 u8 8) u23 23),Z1736,Z1736⟩,⟨(R u49 Z2531 49),(R Z5373 u20 20),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,Z6062,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4371 u23 23),Z7804,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1945 u46 46),Z5068,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2748 56),(R Z5491 u22 22),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3613,(R Z6286 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R Z1147 u88 88),Z4556,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u108 Z2176 108),Z5178,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2985,Z5597,Z2985,Z2985⟩,⟨Z3830,Z6538,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4132 u22 22),(R (R (R Z6778 u64 64) u68 68) u75 75),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1495 93),(R (R Z4769 u8 8) u22 22),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2433 u103 103),Z5296,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R (R Z3179 u46 46) u64 64),Z5899,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z465,(R Z4277 u20 20),(R Z7545 u64 64),Z465⟩,⟨Z1787,(R Z4844 u8 8),Z1787,Z1787⟩,⟨(R u49 Z2586 49),(R (R Z5392 u20 20) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3417,(R Z6106 u75 75),Z3417,Z3417⟩⟩,⟨⟨Z926,(R Z4411 u23 23),(R Z7852 u64 64),Z926⟩,⟨Z1984,(R Z5089 u22 22),Z1984,Z1984⟩,⟨(R u56 Z2790 56),(R Z5515 u23 23),(R u56 Z2790 56),(R u56 Z2790 56)⟩,⟨Z3645,Z6380,Z3645,Z3645⟩⟩,⟨⟨(R u93 Z1286 93),Z4602,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2241 u75 75),(R Z5205 u20 20),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3003,Z5652,Z3003,Z3003⟩,⟨Z3876,Z6570,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3986 u8 8) u20 20),Z6616,(R u65 Z21 65)⟩,⟨(R Z1358 u74 74),Z4663,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2289 108),(R Z5228 u23 23),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3035,Z5701,Z3035,Z3035⟩⟩,⟨⟨Z277,Z4184,(R (R Z6873 u64 64) u68 68),Z277⟩,⟨(R u32 (R u29 Z1556 29) 32),(R (R Z4792 u8 8) u20 20),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u49 Z2498 49),(R (R Z5327 u20 20) u23 23),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3258,(R Z5992 u68 68),Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4320 u22 22),Z7733,(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1839 u44 44),(R (R Z4878 u8 8) u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2639 56),(R (R Z5428 u22 22) u23 23),(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3491,(R Z6196 u74 74),Z3491,Z3491⟩⟩,⟨⟨Z982,Z4451,Z982,Z982⟩,⟨(R u56 Z2044 56),(R Z5114 u23 23),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z5551 u23 23) u103 103),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,⟨Z3718,Z6432,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u8 8),(R Z6672 u64 64),(R u1 Z40 1)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4702,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2325 109),Z5249,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3061,(R Z5793 u103 103),Z3061,Z3061⟩⟩,⟨⟨Z298,(R Z4224 u103 103),(R (R Z7271 u64 64) u74 74),Z298⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4811 u8 8) u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R Z5347 u20 20),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3319,(R Z6022 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R Z776 u75 75),(R Z4350 u22 22),Z7772,(R Z776 u75 75)⟩,⟨(R u109 Z1905 109),(R Z4901 u8 8),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R Z5453 u22 22),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3566,(R Z6244 u75 75),Z3566,Z3566⟩⟩,⟨⟨(R u93 Z1082 93),Z4492,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),Z5148,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2962,(R Z5579 u23 23),Z2962,Z2962⟩,⟨Z3764,(R Z6514 u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4040 u8 8),(R Z6700 u64 64),(R u1 Z100 1)⟩,⟨(R u29 Z1483 29),(R Z4755 u8 8),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),Z5280,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u108 Z3095 108),Z5852,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4254 u20 20) u22 22),(R (R Z7391 u64 64) u75 75),(R Z351 u103 103)⟩,⟨Z1753,(R (R Z4830 u8 8) u103 103),Z1753,Z1753⟩,⟨(R u113 Z2551 113),(R Z5377 u20 20),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3355,Z6078,Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4376 u23 23),Z7810,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1962,(R (R Z5073 u20 20) u22 22),Z1962,Z1962⟩,⟨Z2777,(R Z5496 u22 22),Z2777,Z2777⟩,⟨Z3617,Z6350,Z3617,Z3617⟩⟩,⟨⟨Z1191,Z4572,Z1191,Z1191⟩,⟨Z2204,Z5186,Z2204,Z2204⟩,⟨Z2989,Z5615,Z2989,Z2989⟩,⟨Z3852,Z6550,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4139,(R (R Z6831 u68 68) u92 92),(R u1 Z195 1)⟩,⟨(R u93 Z1499 93),(R Z4774 u8 8),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5302,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3198,Z5942,Z3198,Z3198⟩⟩,⟨⟨Z478,(R (R Z4284 u20 20) u103 103),(R Z7611 u64 64),Z478⟩,⟨(R Z1812 u103 103),(R Z4859 u8 8),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),(R Z5401 u20 20),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3427,Z6130,Z3427,Z3427⟩⟩,⟨⟨Z932,(R Z4416 u23 23),Z932,Z932⟩,⟨Z1993,(R (R Z5094 u22 22) u103 103),Z1993,Z1993⟩,⟨Z2828,(R Z5520 u23 23),Z2828,Z2828⟩,⟨Z3652,Z6392,Z3652,Z3652⟩⟩,⟨⟨(R u93 Z1299 93),Z4619,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5209 u22 22),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3009,Z5667,Z3009,Z3009⟩,⟨Z3880,Z6582,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3990 u8 8) u22 22),Z6624,(R u65 Z25 65)⟩,⟨Z1364,Z4672,Z1364,Z1364⟩,⟨(R u109 Z2313 109),(R Z5233 u23 23),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,(R Z5753 u103 103),Z3042,Z3042⟩⟩,⟨⟨Z286,(R Z4193 u22 22),(R (R Z6882 u64 64) u68 68),Z286⟩,⟨(R u29 Z1569 29),(R (R Z4797 u8 8) u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z5332 u20 20) u23 23) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3263,(R Z5998 u68 68),Z3263,Z3263⟩⟩,⟨⟨Z671,(R Z4332 u22 22),Z7742,Z671⟩,⟨Z1847,(R Z4883 u8 8),Z1847,Z1847⟩,⟨Z2663,(R Z5433 u22 22),Z2663,Z2663⟩,⟨Z3498,(R Z6210 u74 74),Z3498,Z3498⟩⟩,⟨⟨Z988,Z4461,Z988,Z988⟩,⟨(R (R Z2077 u103 103) u120 120),Z5121,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2921 113),(R Z5557 u23 23),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3735,Z6440,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4017 u8 8) u103 103),Z6680,(R u1 Z44 1)⟩,⟨(R u32 Z1414 32),Z4708,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u109 Z2358 109),Z5253,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3075 u44 44) u64 64),Z5809,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z318,Z4232,(R (R Z7319 u64 64) u75 75),Z318⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4816 u8 8) u23 23),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R Z5353 u20 20),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,(R (R Z6028 u64 64) u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4359 u22 22),Z7785,(R u80 (R u76 Z810 76) 80)⟩,⟨Z1924,(R Z5058 u22 22),Z1924,Z1924⟩,⟨(R u113 Z2713 113),(R Z5468 u22 22),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3581,(R Z6258 u75 75),Z3581,Z3581⟩⟩,⟨⟨Z1138,Z4496,Z1138,Z1138⟩,⟨Z2145,Z5160,Z2145,Z2145⟩,⟨Z2973,(R Z5586 u23 23),Z2973,Z2973⟩,⟨Z3774,(R Z6524 u92 92),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4048 u8 8),(R Z6708 u64 64),(R u1 Z104 1)⟩,⟨(R u93 Z1487 93),(R (R Z4760 u8 8) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),(R Z5286 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z5861,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4260 u20 20) u23 23),Z7523,(R u80 Z388 80)⟩,⟨Z1761,(R Z4835 u8 8),Z1761,Z1761⟩,⟨(R u113 Z2555 113),(R (R Z5382 u20 20) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3373,Z6086,Z3373,Z3373⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z4384 u23 23),(R Z7817 u64 64),(R (R Z906 u20 20) u22 22)⟩,⟨Z1969,(R Z5079 u20 20),Z1969,Z1969⟩,⟨(R Z2781 u120 120),(R Z5501 u22 22),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3632,Z6362,Z3632,Z3632⟩⟩,⟨⟨(R Z1197 u88 88),Z4583,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2210 u44 44),(R Z5195 u20 20),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2993,Z5633,Z2993,Z2993⟩,⟨Z3859,Z6558,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4152,(R Z6842 u68 68),(R u1 Z207 1)⟩,⟨(R u32 (R u29 Z1504 29) 32),(R Z4778 u8 8),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u80 Z2470 80),Z5310,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3207,(R Z5958 u68 68),Z3207,Z3207⟩⟩,⟨⟨Z524,(R Z4301 u20 20),(R Z7691 u92 92),Z524⟩,⟨(R Z1817 u103 103),(R Z4865 u8 8),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),(R Z5410 u20 20),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3452,Z6150,Z3452,Z3452⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4421,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1998,(R Z5099 u22 22),Z1998,Z1998⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z5525 u23 23),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3672,(R Z6400 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z1321,(R Z4631 u103 103),Z1321,Z1321⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z5214 u22 22) u103 103),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3020,(R Z5672 u103 103),Z3020,Z3020⟩,⟨Z3884,Z6590,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3922,(R Z6599 u64 64),(R u1 Z8 1)⟩,⟨Z1330,(R Z4644 u103 103),Z1330,Z1330⟩,⟨(R u108 Z2282 108),(R Z5220 u22 22),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3028,(R Z5684 u103 103),Z3028,Z3028⟩⟩,⟨⟨Z244,Z4168,(R Z6854 u68 68),Z244⟩,⟨(R u93 Z1532 93),(R (R (R Z4784 u8 8) u20 20) u22 22),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z5315 u20 20) u22 22),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R Z3234 u64 64),(R Z5974 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z531,(R Z4308 u20 20),(R Z7709 u92 92),Z531⟩,⟨Z1824,(R Z4870 u8 8),Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R (R Z5418 u22 22) u23 23),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3462,(R Z6168 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z969,Z4432,Z969,Z969⟩,⟨Z2032,(R Z5106 u23 23),Z2032,Z2032⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z5531 u23 23),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,⟨Z3684,Z6414,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3996 u8 8) u23 23),Z6658,(R u65 Z32 65)⟩,⟨Z1380,Z4687,Z1380,Z1380⟩,⟨(R u109 Z2318 109),(R Z5239 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3048,(R Z5767 u103 103),Z3048,Z3048⟩⟩,⟨⟨Z291,Z4203,Z7087,Z291⟩,⟨(R u93 Z1594 93),(R (R Z4803 u8 8) u22 22),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),(R (R Z5339 u20 20) u23 23),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3311 u120 120),(R Z6010 u68 68),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4340 u22 22) u103 103),(R Z7758 u64 64),(R Z722 u74 74)⟩,⟨Z1856,(R Z4889 u8 8),Z1856,Z1856⟩,⟨(R Z2675 u120 120),(R Z5445 u22 22),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3506,(R Z6220 u74 74),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4475,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2083,Z5129,Z2083,Z2083⟩,⟨(R u113 Z2939 113),(R (R Z5564 u23 23) u103 103),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3756,(R Z6494 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4027 u8 8),(R Z6686 u64 64),(R (R Z87 u68 68) u74 74)⟩,⟨(R u29 Z1468 29),Z4729,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),Z5270,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u108 Z3081 108),(R Z5830 u103 103),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z334,Z4244,(R (R Z7361 u64 64) u75 75),Z334⟩,⟨Z1730,(R (R Z4821 u8 8) u23 23),Z1730,Z1730⟩,⟨(R u49 Z2528 49),(R Z5360 u20 20),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3333,Z6046,Z3333,Z3333⟩⟩,⟨⟨(R (R u80 Z827 80) u96 96),(R Z4367 u22 22),(R Z7795 u64 64),(R (R u80 Z827 80) u96 96)⟩,⟨Z1937,Z5064,Z1937,Z1937⟩,⟨(R u56 Z2737 56),(R (R Z5483 u22 22) u103 103),(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3591,(R Z6278 u75 75),Z3591,Z3591⟩⟩,⟨⟨(R Z1144 u88 88),Z4508,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5167 u103 103),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2982,Z5593,Z2982,Z2982⟩,⟨Z3823,(R (R Z6532 u64 64) u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4128 u20 20),(R (R Z6769 u68 68) u75 75),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1492 93),(R Z4766 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),Z5292,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z5879,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4265 u20 20),Z7542,(R u1 Z421 1)⟩,⟨Z1771,(R (R Z4841 u8 8) u103 103),Z1771,Z1771⟩,⟨(R u49 Z2577 49),(R Z5388 u20 20),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3388,(R Z6098 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z923,(R Z4403 u23 23),Z7844,Z923⟩,⟨Z1975,(R Z5086 u20 20),Z1975,Z1975⟩,⟨(R Z2786 u120 120),(R Z5512 u23 23),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3641,Z6371,Z3641,Z3641⟩⟩,⟨⟨(R u29 Z1255 29),Z4599,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2220 108),(R Z5201 u20 20),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2998,Z5646,Z2998,Z2998⟩,⟨Z3873,(R Z6566 u64 64),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3980 u8 8),Z6610,(R u1 Z18 1)⟩,⟨(R Z1355 u92 92),Z4652,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5225 u23 23),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3032,Z5691,Z3032,Z3032⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z4179,(R Z6861 u68 68),(R (R Z268 u8 8) u22 22)⟩,⟨(R u93 Z1536 93),(R (R Z4789 u8 8) u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2493 49),(R (R Z5322 u20 20) u22 22),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3245,(R (R Z5988 u68 68) u92 92),Z3245,Z3245⟩⟩,⟨⟨Z618,(R (R Z4314 u22 22) u23 23),(R (R Z7729 u64 64) u92 92),Z618⟩,⟨Z1831,(R Z4875 u8 8),Z1831,Z1831⟩,⟨Z2628,(R (R Z5424 u22 22) u23 23),Z2628,Z2628⟩,⟨Z3467,(R (R Z6190 u74 74) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z979,Z4444,Z979,Z979⟩,⟨(R u56 Z2038 56),(R Z5110 u23 23),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2852 56),(R Z5548 u23 23),(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z3712,Z6426,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4004 u8 8),Z6666,(R u1 Z37 1)⟩,⟨Z1404,Z4697,Z1404,Z1404⟩,⟨(R u109 Z2322 109),Z5245,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3052,Z5786,Z3052,Z3052⟩⟩,⟨⟨Z295,Z4208,(R Z7207 u74 74),Z295⟩,⟨Z1659,(R (R Z4807 u8 8) u22 22),Z1659,Z1659⟩,⟨(R u113 Z2516 113),(R (R Z5344 u20 20) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6018 u68 68),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4347 u22 22),(R Z7767 u64 64),(R Z748 u16 16)⟩,⟨(R u45 Z1873 45),(R Z4895 u8 8),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2679 u120 120),(R Z5449 u22 22),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3524,(R (R Z6232 u64 64) u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u93 Z1070 93),Z4487,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2115 109),Z5135,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2952,(R Z5574 u23 23),Z2952,Z2952⟩,⟨Z3761,(R Z6502 u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4032 u8 8),Z6694,(R u1 Z91 1)⟩,⟨(R u29 Z1473 29),(R (R Z4752 u8 8) u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,Z5276,Z2382,Z2382⟩,⟨Z3089,Z5844,Z3089,Z3089⟩⟩,⟨⟨(R Z348 u103 103),Z4251,(R (R Z7376 u64 64) u75 75),(R Z348 u103 103)⟩,⟨Z1737,(R Z4826 u8 8),Z1737,Z1737⟩,⟨(R u49 Z2532 49),(R (R Z5374 u20 20) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3341,Z6066,Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4372 u23 23),Z7806,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1946 u46 46),Z5070,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2768,(R Z5492 u22 22),Z2768,Z2768⟩,⟨Z3614,(R Z6288 u75 75),Z3614,Z3614⟩⟩,⟨⟨Z1186,(R Z4560 u103 103),Z1186,Z1186⟩,⟨(R Z2187 u74 74),Z5182,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2986,Z5608,Z2986,Z2986⟩,⟨Z3842,Z6540,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4133 u23 23),(R Z6798 u68 68),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1496 93),(R (R Z4770 u8 8) u23 23),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,Z5297,Z2435,Z2435⟩,⟨(R (R Z3181 u46 46) u64 64),Z5903,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z466,(R Z4278 u20 20),Z7559,Z466⟩,⟨Z1788,(R Z4846 u8 8),Z1788,Z1788⟩,⟨(R u49 Z2587 49),(R (R Z5394 u20 20) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3418,Z6114,Z3418,Z3418⟩⟩,⟨⟨Z927,(R Z4412 u23 23),Z927,Z927⟩,⟨Z1987,(R Z5090 u22 22),Z1987,Z1987⟩,⟨(R u56 Z2793 56),(R Z5516 u23 23),(R u56 Z2793 56),(R u56 Z2793 56)⟩,⟨Z3647,Z6382,Z3647,Z3647⟩⟩,⟨⟨(R u93 Z1287 93),Z4603,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2269 108),(R Z5206 u20 20),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3005,Z5663,Z3005,Z3005⟩,⟨Z3877,Z6572,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3987 u8 8) u20 20),Z6618,(R u65 Z22 65)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4667,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2302 45),(R Z5229 u23 23),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3037,Z5705,Z3037,Z3037⟩⟩,⟨⟨Z281,Z4187,(R Z6876 u68 68),Z281⟩,⟨(R u32 (R u29 Z1557 29) 32),(R (R Z4793 u8 8) u20 20),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u49 Z2502 49),(R (R Z5328 u20 20) u23 23),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3259,(R Z5994 u68 68),Z3259,Z3259⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4321 u22 22),Z7735,(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1842 u44 44),(R (R Z4880 u8 8) u103 103),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u56 Z2645 56),(R (R Z5429 u22 22) u23 23),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3493,(R Z6198 u74 74),Z3493,Z3493⟩⟩,⟨⟨Z984,Z4452,Z984,Z984⟩,⟨(R u56 Z2047 56),Z5115,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z5553 u23 23),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,⟨Z3719,Z6434,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4013 u8 8),Z6674,(R u1 Z41 1)⟩,⟨(R (R Z1410 u75 75) u92 92),Z4703,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2326 109),(R Z5250 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,Z5797,Z3067,Z3067⟩⟩,⟨⟨Z299,Z4227,(R Z7285 u74 74),Z299⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4812 u8 8) u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2520 113),(R Z5349 u20 20),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3320,(R Z6024 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4351 u22 22),Z7773,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u109 Z1906 109),(R Z4902 u8 8),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2687 49),(R Z5464 u22 22),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3570,(R (R Z6252 u75 75) u92 92),Z3570,Z3570⟩⟩,⟨⟨(R u93 Z1083 93),Z4493,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2128 109),Z5152,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,(R Z5580 u23 23),Z2965,Z2965⟩,⟨Z3765,(R Z6518 u92 92),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4043 u8 8),Z6702,(R u1 Z101 1)⟩,⟨(R u93 Z1484 93),(R Z4756 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z5283,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3100 u92 92),Z5854,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4256 u20 20) u22 22),(R (R Z7396 u64 64) u75 75),(R Z352 u103 103)⟩,⟨Z1756,(R Z4831 u8 8),Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z5379 u20 20),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,Z6080,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4381 u23 23),(R Z7811 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1963,(R (R Z5074 u20 20) u23 23),Z1963,Z1963⟩,⟨Z2778,(R Z5497 u22 22),Z2778,Z2778⟩,⟨Z3618,Z6352,Z3618,Z3618⟩⟩,⟨⟨Z1193,Z4577,Z1193,Z1193⟩,⟨Z2205,Z5192,Z2205,Z2205⟩,⟨Z2990,Z5620,Z2990,Z2990⟩,⟨Z3854,Z6552,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4140,(R (R Z6833 u68 68) u92 92),(R u1 Z200 1)⟩,⟨Z1500,(R Z4775 u8 8),Z1500,Z1500⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5304,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3201,Z5946,Z3201,Z3201⟩⟩,⟨⟨(R Z480 u12 12),(R Z4288 u20 20),Z7625,(R Z480 u12 12)⟩,⟨(R Z1813 u103 103),(R (R Z4860 u8 8) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),(R Z5402 u20 20),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3428,Z6134,Z3428,Z3428⟩⟩,⟨⟨Z933,(R Z4417 u23 23),Z933,Z933⟩,⟨Z1994,(R Z5095 u22 22),Z1994,Z1994⟩,⟨Z2831,(R Z5522 u23 23),Z2831,Z2831⟩,⟨Z3656,Z6394,Z3656,Z3656⟩⟩,⟨⟨Z1304,(R Z4624 u103 103),Z1304,Z1304⟩,⟨(R u108 Z2274 108),(R Z5210 u22 22),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3011,Z5669,Z3011,Z3011⟩,⟨Z3881,Z6584,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3991 u8 8) u22 22),(R Z6626 u64 64),(R u65 Z26 65)⟩,⟨Z1367,Z4675,Z1367,Z1367⟩,⟨(R u109 Z2314 109),(R Z5234 u23 23),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,Z5758,Z3043,Z3043⟩⟩,⟨⟨Z287,(R Z4196 u22 22),(R (R Z6883 u64 64) u68 68),Z287⟩,⟨(R u93 Z1590 93),(R (R Z4798 u8 8) u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R (R Z5334 u20 20) u23 23),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3291,(R Z6000 u68 68),Z3291,Z3291⟩⟩,⟨⟨Z688,(R Z4333 u22 22),Z7745,Z688⟩,⟨(R u108 Z1849 108),(R Z4884 u8 8),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2664,(R Z5434 u22 22),Z2664,Z2664⟩,⟨Z3500,(R Z6212 u74 74),Z3500,Z3500⟩⟩,⟨⟨Z1019,Z4463,Z1019,Z1019⟩,⟨(R Z2078 u103 103),Z5122,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2927 113),(R Z5558 u23 23),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3737,Z6442,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4019 u8 8) u103 103),Z6681,(R u1 Z45 1)⟩,⟨Z1417,Z4723,Z1417,Z1417⟩,⟨(R u109 Z2359 109),Z5255,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R Z3077 u44 44) u64 64),Z5810,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4233,(R (R Z7345 u75 75) u92 92),(R (R Z321 u8 8) u23 23)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4817 u8 8) u23 23),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5354 u20 20),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z6030,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z812 80),(R Z4360 u22 22),(R Z7786 u64 64),(R u80 Z812 80)⟩,⟨Z1930,(R Z5059 u23 23),Z1930,Z1930⟩,⟨(R u113 Z2719 113),(R Z5474 u22 22),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3582,(R Z6262 u75 75),Z3582,Z3582⟩⟩,⟨⟨Z1139,Z4501,Z1139,Z1139⟩,⟨Z2146,Z5162,Z2146,Z2146⟩,⟨Z2975,Z5588,Z2975,Z2975⟩,⟨Z3793,(R Z6526 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4123,(R Z6710 u64 64),(R u65 Z126 65)⟩,⟨(R u93 Z1488 93),(R Z4761 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2396 45),(R Z5287 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z5866,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 Z394 80),(R Z4261 u20 20),Z7531,(R u80 Z394 80)⟩,⟨Z1762,(R Z4836 u8 8),Z1762,Z1762⟩,⟨(R u113 Z2556 113),(R Z5383 u20 20),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3375,Z6088,Z3375,Z3375⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4392 u23 23) u103 103),Z7835,(R Z907 u20 20)⟩,⟨Z1971,(R (R Z5080 u20 20) u103 103),Z1971,Z1971⟩,⟨(R Z2782 u120 120),(R Z5502 u22 22),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3633,Z6366,Z3633,Z3633⟩⟩,⟨⟨(R Z1198 u88 88),Z4584,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2211 u44 44),(R Z5196 u20 20),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2994,Z5638,Z2994,Z2994⟩,⟨Z3860,Z6560,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4156,(R Z6846 u68 68),(R u65 Z221 65)⟩,⟨(R u29 Z1506 29),(R Z4779 u8 8),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2472 108),Z5311,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3208,(R (R Z5962 u68 68) u74 74),Z3208,Z3208⟩⟩,⟨⟨Z525,(R Z4302 u20 20),(R (R Z7696 u64 64) u92 92),Z525⟩,⟨Z1818,(R Z4866 u8 8),Z1818,Z1818⟩,⟨(R u113 Z2605 113),(R Z5411 u20 20),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3454,Z6154,Z3454,Z3454⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4423,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1999,(R Z5100 u22 22),Z1999,Z1999⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z5526 u23 23),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3675,(R Z6406 u92 92),Z3675,Z3675⟩⟩,⟨⟨Z1322,(R Z4632 u103 103),Z1322,Z1322⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5215 u22 22),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3021,Z5675,Z3021,Z3021⟩,⟨Z3885,Z6592,Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38011 ok38011)
