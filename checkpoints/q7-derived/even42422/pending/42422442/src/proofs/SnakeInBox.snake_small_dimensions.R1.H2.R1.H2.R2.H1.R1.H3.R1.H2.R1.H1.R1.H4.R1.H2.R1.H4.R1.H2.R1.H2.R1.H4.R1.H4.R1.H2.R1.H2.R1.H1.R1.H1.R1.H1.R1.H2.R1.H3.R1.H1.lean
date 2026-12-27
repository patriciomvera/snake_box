import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s16403 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 138551351017536) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 31338833158153) (lf 48934106488855) (lf 3424565)) (node (node (lf 7379454317793767399556) (lf 1163278) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 101716973625493) (lf 1810589) (lf 6420223621556246741008)) (node (node (lf 46732801155093) (lf 1933420) (lf 46732801155093) (lf 46732801155093)) (lf 4094074909) (lf 132506789404873) (lf 95667980976156)) (node (node (lf 119307280490633) (lf 9076843038133824847960) (lf 119307280490633) (lf 119307280490633)) (lf 110514274869385) (lf 1135041811574325428) (lf 123156577386536))) (node (node (node (lf 4630814725) (lf 138554572243056) (lf 4630814725) (lf 4630814725)) (lf 1044936279962452104) (lf 9076798002144061571222) (lf 3457359)) (node (node (lf 11610988683) (lf 8781695092272004923406) (lf 11610988683) (lf 11610988683)) (lf 7010591510958326464662) (lf 193520556818524) (lf 105562780467216)) (node (node (lf 117110136348821) (lf 130856380121176) (lf 117110136348821) (lf 117110136348821)) (lf 4362592311) (lf 16980484331) (lf 117658213859356)) (node (lf 120958896808076) (lf 1663173) (lf 16980517057) (lf 117659287601196))) (node (node (node (lf 2617434119) (lf 6789140484234552836104) (lf 2617434119) (lf 2617434119)) (lf 1062952877763674252) (lf 119311441764505) (lf 3309929)) (node (node (lf 3154370575) (lf 8560117993903508357140) (lf 3154370575) (lf 3154370575)) (lf 11511025036863824265240) (lf 7047258149) (lf 92369177608216)) (node (node (lf 118208171548823) (lf 135251071254566) (lf 118208171548823) (lf 118208171548823)) (lf 175926223011896) (lf 1974385) (lf 9297942726354516951070)) (node (lf 10773348927599102173188) (lf 1646737) (lf 3211529) (lf 123156980039726))) (node (node (node (lf 79790579942186610048679940) (lf 8560117987306438590472) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12282388627) (lf 122060556353738) (lf 3473789)) (node (node (lf 1224988445433233416) (lf 9076843001849941131286) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 516147) (lf 7449927751) (lf 131951596797976)) (node (node (lf 1253401) (lf 127556637229126) (lf 1253401) (lf 1253401)) (lf 126458200129735) (lf 16309182643) (lf 123155906297886)) (node (lf 96218610196615) (lf 119311307530389) (lf 3473695) (lf 116560447045686)))) (node (node (node (node (lf 1138823) (lf 117661166649416) (lf 1138823) (lf 1138823)) (lf 101716168335525) (lf 119311441748119) (lf 3391803)) (node (node (lf 11476787339) (lf 118756785979406) (lf 11476787339) (lf 11476787339)) (lf 6936804533563976614036) (lf 794719) (lf 94567664025616)) (node (node (lf 99516071190675) (lf 107764488110136) (lf 99516071190675) (lf 99516071190675)) (lf 8389107741) (lf 128108474212521) (lf 7822239228152575868956)) (node (lf 972861642219094152) (lf 128106595147913) (lf 135805928259798) (lf 8264952087519248678956))) (node (node (node (lf 13221568645) (lf 78074452492296) (lf 13221568645) (lf 13221568645)) (lf 11611234443) (lf 53332287348821) (lf 3211609)) (node (node (lf 95118293082253) (lf 107762072190996) (lf 95118293082253) (lf 95118293082253)) (lf 9076653868811560468630) (lf 1843421) (lf 9298113855443775946768)) (node (node (lf 7822230220957683957892) (lf 6789149506826970382372) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228309023) (lf 139104396091565) (lf 138548935098396)) (node (lf 1288081174635470870) (lf 1941701) (lf 16913400000) (lf 138550008840236))) (node (node (node (lf 11208302727) (lf 8560036922513145774088) (lf 11208302727) (lf 11208302727)) (lf 11142328850567594852366) (lf 1008925627905638552) (lf 3457393)) (node (node (lf 96216999387271) (lf 108861718052886) (lf 96216999387271) (lf 96216999387271)) (lf 106115288719513) (lf 15906709733) (lf 95667712540696)) (node (node (lf 100615985488019) (lf 108863999754296) (lf 100615985488019) (lf 100615985488019)) (lf 1459221259681832964) (lf 16175194345) (lf 100066161770526)) (node (lf 125906229469349) (lf 131956429357200) (lf 3490065) (lf 8265006135112823734324))) (node (node (node (lf 110511187370119) (lf 7969885227341442498568) (lf 110511187370119) (lf 110511187370119)) (lf 31339638464533) (lf 6510321693) (lf 6198790635077291409424)) (node (node (lf 9731956873) (lf 108862657576996) (lf 9731956873) (lf 9731956873)) (lf 1564861) (lf 16577798375) (lf 7822131141761518780444)) (node (node (lf 48929945346057) (lf 130856380121176) (lf 48929945346057) (lf 48929945346057)) (lf 126458200121478) (lf 13724936101522781667380) (lf 138549069316126)) (node (lf 819750800968704134) (lf 134704738771093) (lf 3195173) (lf 138550679928886)))) (node (node (node (node (lf 872488965) (lf 117661971955796) (lf 872488965) (lf 872488965)) (lf 128104447402121) (lf 135804116164807) (lf 3506497)) (node (node (lf 24740152582149) (lf 90169483231246) (lf 24740152582149) (lf 24740152582149)) (lf 9002857884217955877012) (lf 15101321431) (lf 95667175669776)) (node (node (lf 117110136283283) (lf 108864805060676) (lf 117110136283283) (lf 117110136283283)) (lf 16980123837) (lf 1080992019110232232) (lf 105563585773596)) (node (lf 972878684850651272) (lf 128106595131529) (lf 2072701) (lf 9297978762848117375020))) (node (node (node (lf 13221666949) (lf 1114120) (lf 13221666949) (lf 13221666949)) (lf 59926403915789) (lf 53332287332425) (lf 3408225)) (node (node (lf 11610988677) (lf 7231862348601457147924) (lf 11610988677) (lf 11610988677)) (lf 31339772813337) (lf 1925349) (lf 131951059927056)) (node (node (lf 47832447000599) (lf 108862657576996) (lf 47832447000599) (lf 47832447000599)) (lf 12953575583) (lf 9298240007368016167084) (lf 92369580261406)) (node (lf 104464276177038) (lf 1941645) (lf 138554573062336) (lf 98967723868206))) (node (node (node (lf 13355835527) (lf 118756383326216) (lf 13355835527) (lf 13355835527)) (lf 1071952929991475342) (lf 761931) (lf 3277175)) (node (node (lf 6420178585566483398790) (lf 91269531746326) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 101716973658265) (lf 16443613413) (lf 100065759117336)) (node (node (lf 118208171532423) (lf 108864805060676) (lf 118208171532423) (lf 118208171532423)) (lf 15369674949) (lf 16175177961) (lf 109961766567966)) (node (lf 1026915284316102788) (lf 14295916691) (lf 3424537) (lf 116560312827956))) (node (node (node (lf 110511187370117) (lf 1146892) (lf 110511187370117) (lf 110511187370117)) (lf 93091568025198314593337364) (lf 15101305045) (lf 6346382602065745772560)) (node (node (lf 12013707411) (lf 107763280150566) (lf 12013707411) (lf 12013707411)) (lf 1564843) (lf 16040911047) (lf 92369446043676)) (node (node (lf 10330573028832560988168) (lf 7305793459875714990136) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 40136939708425) (lf 134706483601589) (lf 100066832859176)) (node (lf 1035927981531652230) (lf 9003002018649834406084) (lf 3211559) (lf 109964048269376)))) (node (node (node (node (lf 1409392645) (lf 1736788) (lf 1409392645) (lf 1409392645)) (lf 1044936279962468516) (lf 122609976533143) (lf 3293509)) (node (node (lf 95117487743115) (lf 129751902421006) (lf 95117487743115) (lf 95117487743115)) (lf 65424767508503) (lf 1843297) (lf 9297969740255699828752)) (node (node (lf 99516071190661) (lf 127556637229126) (lf 99516071190661) (lf 99516071190661)) (lf 12684992669) (lf 1071986469458493610) (lf 109961632350236)) (node (lf 1279072875734867980) (lf 8560262138234951729288) (lf 16980549869) (lf 105564659515436))) (node (node (node (lf 1006706695) (lf 118756383326216) (lf 1006706695) (lf 1006706695)) (lf 95119232770189) (lf 12691792317210438565912) (lf 3514795)) (node (node (lf 25840603766799) (lf 134150351650836) (lf 25840603766799) (lf 25840603766799)) (lf 35737953542185) (lf 1990891) (lf 85772107743256)) (node (node (lf 100615582834835) (lf 107763280150566) (lf 100615582834835) (lf 100615582834835)) (lf 1581121) (lf 132507192058031) (lf 6641611579735509680158)) (node (lf 999903581552427150) (lf 7449665551) (lf 3482023) (lf 105564793733166))) (node (node (node (lf 1122313) (lf 134149546344456) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 1810635) (lf 3375485)) (node (node (lf 783713206245908614) (lf 129752439291926) (lf 783713206245908614) (lf 783713206245908614)) (lf 833265998702641304) (lf 16443547813) (lf 116558433779736)) (node (node (lf 7896026205551489900690) (lf 130855037943876) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 5839069255) (lf 7986913395) (lf 116558836432926)) (node (lf 30239724216359) (lf 64327403610181) (lf 3473693) (lf 1474612))) (node (node (node (lf 7379382255801213173892) (lf 107761535320076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 134702591025331) (lf 1810645) (lf 7084261372214724771856)) (node (node (lf 945853788350218387) (lf 1605700) (lf 945853788350218387) (lf 945853788350218387)) (lf 4362575917) (lf 15503777959) (lf 9297933718055750565916)) (node (node (lf 119307280507029) (lf 8560181070686570725444) (lf 119307280507029) (lf 119307280507029)) (lf 57730333745221) (lf 134705544077493) (lf 109962437656616)) (node (lf 57727112241189) (lf 9003002017000365523092) (lf 3359023) (lf 117660629778496))))) (node (node (node (node (node (lf 1106053) (lf 1572928) (lf 1106053) (lf 1106053)) (lf 57728185999397) (lf 65426915254295) (lf 3211577)) (node (node (lf 1006739467) (lf 101164599672846) (lf 1006739467) (lf 1006739467)) (lf 134702591025317) (lf 16980353181) (lf 8264898028930557345808)) (node (node (lf 46732801187861) (lf 1949806) (lf 46732801187861) (lf 46732801187861)) (lf 8389107765) (lf 132506789404841) (lf 98966515908636)) (node (lf 119309428007061) (lf 14564270279) (lf 13798700558169410289718) (lf 138549740404776))) (node (node (node (lf 9463472261) (lf 1966192) (lf 9463472261) (lf 9463472261)) (lf 1400875) (lf 9076770979996205891734) (lf 3539279)) (node (node (lf 86321394720901) (lf 82473304375316) (lf 86321394720901) (lf 86321394720901)) (lf 9076653869361651925158) (lf 193520556818520) (lf 105562780467216)) (node (node (lf 117110136283269) (lf 134155988795496) (lf 117110136283269) (lf 117110136283269)) (lf 4362592303) (lf 15906726061) (lf 117658213859356)) (node (lf 990895282651824268) (lf 1941707) (lf 16980385985) (lf 123156845821996))) (node (node (node (lf 4765048839) (lf 8560027915313891016712) (lf 4765048839) (lf 4765048839)) (lf 1062952877763625100) (lf 123709622509721) (lf 3309933)) (node (node (lf 87420906365067) (lf 9003056024455457079316) (lf 87420906365067) (lf 87420906365067)) (lf 106115288719541) (lf 7315693637) (lf 94568200896536)) (node (node (lf 100615582834823) (lf 8560118003799113007142) (lf 100615582834823) (lf 100615582834823)) (lf 12953575609) (lf 62129856946281) (lf 95668115193886)) (node (lf 99517413531813) (lf 1974497) (lf 3293449) (lf 1425454))) (node (node (node (lf 79791760605869319544422404) (lf 7305793433487435923464) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 16308953267) (lf 1810525) (lf 3506557)) (node (node (lf 149534722342924) (lf 1343524) (lf 149534722342924) (lf 149534722342924)) (lf 516139) (lf 7986798663) (lf 1245208)) (node (node (lf 13745439023113) (lf 129755660517446) (lf 13745439023113) (lf 13745439023113)) (lf 117661167575174) (lf 1108019665060905138) (lf 131951999451166)) (node (lf 127005338443943) (lf 134704470319301) (lf 3490079) (lf 116560447045686)))) (node (node (node (node (lf 1204359) (lf 123158724870216) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 122610110881991) (lf 3375425)) (node (node (lf 13624270987) (lf 127552879132686) (lf 13624270987) (lf 13624270987)) (lf 9002857885867424759972) (lf 6510338079) (lf 9297933711458680799248)) (node (node (lf 117108257235091) (lf 108863999754296) (lf 117108257235091) (lf 117108257235091)) (lf 12953559221) (lf 1080992019110461640) (lf 100066027552796)) (node (lf 972878684850667668) (lf 14564270277) (lf 135805928259766) (lf 98967589650476))) (node (node (node (lf 10000375941) (lf 82472499068936) (lf 10000375941) (lf 10000375941)) (lf 15772000427) (lf 53332287348809) (lf 3277145)) (node (node (lf 10537279629) (lf 108861583835156) (lf 10537279629) (lf 10537279629)) (lf 1515577) (lf 1843417) (lf 116557896908816)) (node (node (lf 1237015) (lf 8560036937906308562980) (lf 1237015) (lf 1237015)) (lf 4228243487) (lf 16175177901) (lf 1277980)) (node (lf 1288081174635470862) (lf 1613965) (lf 16913268928) (lf 1409068))) (node (node (node (lf 13355786375) (lf 101164197019656) (lf 13355786375) (lf 13355786375)) (lf 96218744414351) (lf 1008925627905540248) (lf 3482023)) (node (node (lf 96217938927759) (lf 118757322850326) (lf 96217938927759) (lf 96217938927759)) (lf 101717107875993) (lf 16443580645) (lf 98966247473176)) (node (node (lf 118208171532435) (lf 118759604551736) (lf 118208171532435) (lf 118208171532435)) (lf 11953940565910847266820) (lf 16175194345) (lf 100066161770526)) (node (lf 125906229502117) (lf 5839167571) (lf 3522833) (lf 105565196386356))) (node (node (node (lf 110512261111943) (lf 8560181037701221892104) (lf 110512261111943) (lf 110512261111943)) (lf 64325255864341) (lf 8389369941) (lf 6715299469142098378768)) (node (node (lf 79724123619464) (lf 118758262374436) (lf 79724123619464) (lf 79724123619464)) (lf 1548467) (lf 15638257863) (lf 86871887822876)) (node (node (lf 48932092846103) (lf 135254426697816) (lf 48932092846103) (lf 48932092846103)) (lf 1646665) (lf 13724936101521842143284) (lf 7084324435803647606824)) (node (lf 1035927981531660455) (lf 134705007206597) (lf 3260709) (lf 1490998)))) (node (node (node (node (lf 1409359877) (lf 131955623329876) (lf 1409359877) (lf 1409359877)) (lf 101716168319113) (lf 118211661586583) (lf 3522881)) (node (node (lf 24740957921293) (lf 107761669537806) (lf 24740957921293) (lf 24740957921293)) (lf 9002857885867424645268) (lf 15101321375) (lf 95667175669776)) (node (node (lf 86321931657349) (lf 118760409858116) (lf 86321931657349) (lf 86321931657349)) (lf 12685058221) (lf 1080992018976014504) (lf 105563585773596)) (node (lf 1286173) (lf 15638143177) (lf 1711436585662906428) (lf 100067101294636))) (node (node (node (lf 13221798021) (lf 101164197019656) (lf 13221798021) (lf 13221798021)) (lf 11068316684945203691532) (lf 53332287332377) (lf 3440993)) (node (node (lf 11611119757) (lf 7969732111551181389844) (lf 11611119757) (lf 11611119757)) (lf 35737953558569) (lf 1990885) (lf 138548129792016)) (node (node (lf 30238650327059) (lf 127554355527716) (lf 30238650327059) (lf 30238650327059)) (lf 12819292335) (lf 1957999) (lf 92369580261406)) (node (lf 122056462221454) (lf 15906611397) (lf 3260675) (lf 7822239238048180518958))) (node (node (node (lf 11208417415) (lf 127552476479496) (lf 11208417415) (lf 11208417415)) (lf 1071961176664260750) (lf 778323) (lf 3449251)) (node (node (lf 711647915559436422) (lf 101165136543766) (lf 711647915559436422) (lf 711647915559436422)) (lf 106115288604825) (lf 15906676933) (lf 105563317338136)) (node (node (lf 118209782210711) (lf 118760409858116) (lf 118209782210711) (lf 118209782210711)) (lf 14295801989) (lf 1974509) (lf 109961766567966)) (node (lf 1026919682362613892) (lf 16309215443) (lf 3375389) (lf 123157382692916))) (node (node (node (lf 92919001391241) (lf 129751768203276) (lf 92919001391241) (lf 92919001391241)) (lf 93091568025196665124454420) (lf 1843421) (lf 85771570872336)) (node (node (lf 14161191059) (lf 108862791794726) (lf 14161191059) (lf 14161191059)) (lf 1466539) (lf 16040911015) (lf 6641602571436743295004)) (node (node (lf 10330573028832560971784) (lf 8560172056890246201400) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 57730333745223) (lf 139104664461525) (lf 8265006128515753967656)) (node (lf 1384489) (lf 8117540287063797563540) (lf 3260711) (lf 116561118134336)))) (node (node (node (node (lf 2483134469) (lf 131955757547606) (lf 2483134469) (lf 2483134469)) (lf 1044928033423917192) (lf 135804116066455) (lf 3211591)) (node (node (lf 9731940491) (lf 130851414065166) (lf 9731940491) (lf 9731940491)) (lf 65424633159703) (lf 1585320401457348696) (lf 98965710602256)) (node (node (lf 117108257235077) (lf 135253218738246) (lf 117108257235077) (lf 117108257235077)) (lf 16980091053) (lf 1941613) (lf 116558702215196)) (node (lf 103364630315148) (lf 1663051) (lf 16980549821) (lf 109962706092076))) (node (node (node (lf 2617319431) (lf 127552476479496) (lf 2617319431) (lf 2617319431)) (lf 846771849111306380) (lf 12691760790363645214744) (lf 3539297)) (node (node (lf 2080514063) (lf 7231952420594004721684) (lf 2080514063) (lf 2080514063)) (lf 35737953542169) (lf 133056612319460) (lf 6420178589958019465240)) (node (node (lf 118207768879251) (lf 127554489745446) (lf 118207768879251) (lf 118207768879251)) (lf 1441187619047702584) (lf 131957436268774) (lf 7822203200455068467230)) (node (lf 1351717) (lf 1504262754990112782) (lf 3514795) (lf 109962840309806))) (node (node (node (lf 22541666230281) (lf 135249057988616) (lf 22541666230281) (lf 22541666230281)) (lf 12282405043) (lf 1827027) (lf 3391869)) (node (node (lf 783713206178758790) (lf 135249997512726) (lf 783713206178758790) (lf 783713206178758790)) (lf 864792845495894168) (lf 15369543845) (lf 116558433779736)) (node (node (lf 7896026202252887867526) (lf 134153572876356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12027736550504451858438) (lf 16577896691) (lf 117658348077086)) (node (lf 10847144907794660253702) (lf 48933972254741) (lf 3490077) (lf 138550545711156))) (node (node (node (lf 7379454313395251101828) (lf 108861046964236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 134702322573461) (lf 16980353237) (lf 86871082516496)) (node (node (lf 1220629) (lf 1622086) (lf 1220629) (lf 1220629)) (lf 4362575901) (lf 9076870068535266164902) (lf 94568469331996)) (node (node (lf 101715094462601) (lf 8560262135479863541828) (lf 101715094462601) (lf 101715094462601)) (lf 48933166948361) (lf 1135041812513980596) (lf 116559507521576)) (node (lf 31338833174537) (lf 9003002018649834291348) (lf 3506479) (lf 123158187999296))))) (node (node (node (node (node (lf 1138821) (lf 138551351017536) (lf 1138821) (lf 1138821)) (lf 57727112224777) (lf 65426780905495) (lf 3277113)) (node (node (lf 9597722763) (lf 107761669537806) (lf 9597722763) (lf 9597722763)) (lf 134702591025301) (lf 1826911) (lf 92368640737296)) (node (node (lf 83418980840614172431630340) (lf 1998964) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 4094009373) (lf 128108608430249) (lf 98966515908636)) (node (lf 119309428007049) (lf 15638012103) (lf 135805995245751) (lf 1376296))) (node (node (node (lf 10000343173) (lf 2064508) (lf 10000343173) (lf 10000343173)) (lf 3154485291) (lf 9076798002144061472918) (lf 3391829)) (node (node (lf 95117487743109) (lf 1212436) (lf 95117487743109) (lf 95117487743109)) (lf 9076626847213796245654) (lf 193520556802136) (lf 109960827043856)) (node (node (lf 6641530511650192507012) (lf 135255768875116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362592287) (lf 132507057823917) (lf 131951865233436)) (node (lf 1302559) (lf 1663117) (lf 16175079617) (lf 131952938975276))) (node (node (node (lf 9597689991) (lf 91268592222216) (lf 9597689991) (lf 9597689991)) (lf 61026049777679) (lf 119311441666201) (lf 3285391)) (node (node (lf 96216999387275) (lf 1228822) (lf 96216999387275) (lf 96216999387275)) (lf 101717107974297) (lf 7315693605) (lf 94568200896536)) (node (node (lf 118207768879239) (lf 8560181054193896308774) (lf 118207768879239) (lf 118207768879239)) (lf 12953559225) (lf 202317723713644) (lf 98966650126366)) (node (lf 95119098552453) (lf 1843345) (lf 3408145) (lf 100067638165556))) (node (node (node (lf 84122371432583) (lf 7969876220142187741192) (lf 84122371432583) (lf 84122371432583)) (lf 1089971177462849682) (lf 6510321749) (lf 3539325)) (node (node (lf 149534722342920) (lf 101166076067876) (lf 149534722342920) (lf 149534722342920)) (lf 417835) (lf 7986798631) (lf 138548666662936)) (node (node (lf 31337759301653) (lf 130855172161606) (lf 31337759301653) (lf 31337759301653)) (lf 126457260597382) (lf 2007157) (lf 138549069316126)) (node (lf 100617059360903) (lf 117112149942421) (lf 3522847) (lf 123157516910646)))) (node (node (node (node (lf 1204363) (lf 138551887888456) (lf 1204363) (lf 1204363)) (lf 101716168335497) (lf 122610110881943) (lf 3408193)) (node (node (lf 909820592747806859) (lf 130851414065166) (lf 909820592747806859) (lf 909820592747806859)) (lf 9002857885867424759956) (lf 6376054815) (lf 94567664025616)) (node (node (lf 99516339626131) (lf 118759604551736) (lf 99516339626131) (lf 99516339626131)) (lf 12953559213) (lf 1080992019110461608) (lf 100066027552796)) (node (lf 7969822186296669536392) (lf 15638012101) (lf 135805928128694) (lf 7084369473998944649260))) (node (node (node (lf 11074117765) (lf 90169080578056) (lf 11074117765) (lf 11074117765)) (lf 11745452171) (lf 53332287348761) (lf 3318163)) (node (node (lf 11611021453) (lf 118757188632596) (lf 11611021453) (lf 11611021453)) (lf 35737953558581) (lf 942181) (lf 117657408552976)) (node (node (lf 30238650343447) (lf 8781397866791225835556) (lf 30238650343447) (lf 30238650343447)) (lf 12953575607) (lf 16980484325) (lf 138548935098396)) (node (lf 105014031999119) (lf 1941725) (lf 138554573062336) (lf 138550008840236))) (node (node (node (lf 10134610055) (lf 107761266884616) (lf 10134610055) (lf 10134610055)) (lf 855780147877691534) (lf 1008925627771322520) (lf 3309941)) (node (node (lf 96217938911371) (lf 127553416003606) (lf 96217938911371) (lf 96217938911371)) (lf 106115288703145) (lf 15638241477) (lf 98966247473176)) (node (node (lf 118209782145171) (lf 127555697705016) (lf 118209782145171) (lf 118209782145171)) (lf 1459221260487139332) (lf 1974511) (lf 105563719991326)) (node (lf 810742502202318980) (lf 14430150867) (lf 3277077) (lf 105565196386356))) (node (node (node (lf 84122371432581) (lf 8560262102494514708488) (lf 84122371432581) (lf 84122371432581)) (lf 93089501971846011145191444) (lf 6241820701) (lf 83572547584016)) (node (node (lf 1543675923) (lf 127554355527716) (lf 1543675923) (lf 1543675923)) (lf 1548459) (lf 15638257831) (lf 86871887822876)) (node (node (lf 48932092846101) (lf 130857453863016) (lf 48932092846101) (lf 48932092846101)) (lf 48933166964805) (lf 139104664576213) (lf 95668786282536)) (node (lf 1035923583082487942) (lf 121510330671253) (lf 3309861) (lf 138550679928886)))) (node (node (node (node (lf 2483101701) (lf 131955623329876) (lf 2483101701) (lf 2483101701)) (lf 128105521160329) (lf 135804116164759) (lf 3547567)) (node (node (lf 24740957888517) (lf 108861181181966) (lf 24740957888517) (lf 24740957888517)) (lf 31339772698647) (lf 14967038111) (lf 8264952072126085890064)) (node (node (lf 99516339658901) (lf 127556503011396) (lf 99516339658901) (lf 99516339658901)) (lf 12685058205) (lf 7449976939) (lf 109961632350236)) (node (lf 1279072873654419468) (lf 14564270217) (lf 1711436585126035516) (lf 8265006130714777223212))) (node (node (node (lf 7231862348606289805445) (lf 107761266884616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11068532865973856059428) (lf 48933972287513) (lf 3473761)) (node (node (lf 6346382602072256233604) (lf 8560027921910960783380) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 35737953558553) (lf 1925351) (lf 1179664)) (node (node (lf 47832447049751) (lf 8560118002699601379364) (lf 47832447049751) (lf 47832447049751)) (lf 12819292319) (lf 7584210991) (lf 7084324430306089467934)) (node (lf 122058542669974) (lf 15906414733) (lf 3318163) (lf 9297978763947629002798))) (node (node (node (lf 13355901063) (lf 129751499767816) (lf 13355901063) (lf 13355901063)) (lf 1071961176664227982) (lf 1827037) (lf 3187075)) (node (node (lf 783705509597364358) (lf 107762206408726) (lf 783705509597364358) (lf 783705509597364358)) (lf 864792845495992488) (lf 15906676901) (lf 105563317338136)) (node (node (lf 118209782145159) (lf 127556503011396) (lf 118209782145159) (lf 118209782145159)) (lf 1026937276696404100) (lf 1974505) (lf 116558836432926)) (node (lf 1026919682631049348) (lf 14430134419) (lf 3391773) (lf 131953475846196))) (node (node (node (lf 110512261243017) (lf 90169349013516) (lf 110512261243017) (lf 110512261243017)) (lf 101716973740197) (lf 16980386013) (lf 9297861653864642740240)) (node (node (lf 12013723795) (lf 118758396592166) (lf 12013723795) (lf 12013723795)) (lf 104466222563498) (lf 16577781959) (lf 6715389547731715719196)) (node (node (lf 84122774184073) (lf 8560181064089500958776) (lf 84122774184073) (lf 84122774184073)) (lf 48933166964745) (lf 139104664461493) (lf 105564391079976)) (node (lf 31338833174565) (lf 9003002018649834406036) (lf 3391789) (lf 9298113881832055013440)))) (node (node (node (node (lf 2483200005) (lf 1753174) (lf 2483200005) (lf 2483200005)) (lf 8560118005452542083208) (lf 9076798002144061571270) (lf 3359055)) (node (node (lf 95118293049483) (lf 8781532962685419290638) (lf 95118293049483) (lf 95118293049483)) (lf 135802102669479) (lf 1585320401457348696) (lf 100065222246416)) (node (node (lf 117110136316053) (lf 127557845188696) (lf 117110136316053) (lf 117110136316053)) (lf 16980091037) (lf 68727060930605) (lf 9298113862040845713436)) (node (lf 120956816359564) (lf 1925323) (lf 1139544861982818492) (lf 116559775957036))) (node (node (node (lf 4764803079) (lf 6125057697579801018376) (lf 4764803079) (lf 4764803079)) (lf 1062952877763674276) (lf 123709622509781) (lf 3178857)) (node (node (lf 3154255887) (lf 7305739396888977145876) (lf 3154255887) (lf 3154255887)) (lf 31339638497305) (lf 7852597349) (lf 86871619387416)) (node (node (lf 87421443301511) (lf 129753513033766) (lf 87421443301511) (lf 87421443301511)) (lf 175926223028284) (lf 131957436268718) (lf 8264925058224903012382)) (node (lf 29140078370853) (lf 1843401) (lf 3547567) (lf 116559910174766))) (node (node (node (lf 40133852274697) (lf 7231952413996934955016) (lf 40133852274697) (lf 40133852274697)) (lf 12148170899) (lf 1827019) (lf 3416479)) (node (node (lf 1187857) (lf 8560181045397803286550) (lf 1187857) (lf 1187857)) (lf 516157) (lf 7449944167) (lf 117657945423896)) (node (node (lf 7896026205551489900678) (lf 135253084520516) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 127008023060679) (lf 16443662547) (lf 117658348077086)) (node (lf 10847144912192706764806) (lf 64327403610133) (lf 3359007) (lf 105565330604086))) (node (node (node (lf 7379454317793297612932) (lf 135249326424076) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 103916265447589) (lf 14832803997) (lf 86871082516496)) (node (node (lf 29139004497941) (lf 1769560) (lf 29139004497941) (lf 29139004497941)) (lf 8389140541) (lf 62129453998121) (lf 95667980976156)) (node (node (lf 119309428007063) (lf 8560262136579375169606) (lf 119309428007063) (lf 119309428007063)) (lf 57729259970569) (lf 1135041812513849524) (lf 116559507521576)) (node (lf 57728185999399) (lf 1761367) (lf 3522863) (lf 123158187999296))))) (node (node (node (node (node (lf 1204357) (lf 116561655005256) (lf 1204357) (lf 1204357)) (lf 57728185999369) (lf 119311441748167) (lf 3359035)) (node (node (lf 13624254603) (lf 108861181181966) (lf 13624254603) (lf 13624254603)) (lf 134702322458773) (lf 6510338135) (lf 8264916043329066860560)) (node (node (lf 86321931657363) (lf 2015350) (lf 86321931657363) (lf 86321931657363)) (lf 8389107757) (lf 132506789388457) (lf 7084369465202851627036)) (node (lf 828746454143238280) (lf 13490512009) (lf 135805189939383) (lf 138549740404776))) (node (node (node (lf 11074084997) (lf 76974940848136) (lf 11074084997) (lf 11074084997)) (lf 11745468587) (lf 1777753) (lf 3424597)) (node (node (lf 9731940485) (lf 101165002326036) (lf 9731940485) (lf 9731940485)) (lf 9076653869361651826838) (lf 1843423) (lf 116557896908816)) (node (node (lf 7822230218758660702340) (lf 91270471270436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228309039) (lf 16980517101) (lf 131951865233436)) (node (lf 1288081172555022350) (lf 15906463941) (lf 16913400032) (lf 131952938975276))) (node (node (node (lf 10134560903) (lf 6789149491433807593480) (lf 10134560903) (lf 10134560903)) (lf 11142112669538808283150) (lf 119311307448473) (lf 3408241)) (node (node (lf 87420906365063) (lf 101165136543766) (lf 87420906365063) (lf 87420906365063)) (lf 106115288719529) (lf 6778560549) (lf 6641611576436974796824)) (node (node (lf 118209782161559) (lf 107764488110136) (lf 118209782161559) (lf 118209782161559)) (lf 106115624304824) (lf 202317723697256) (lf 98966650126366)) (node (lf 99517145063557) (lf 1974417) (lf 3457297) (lf 100067638165556))) (node (node (node (lf 92919001325703) (lf 8560172030501967134728) (lf 92919001325703) (lf 92919001325703)) (lf 1482805) (lf 8389402717) (lf 3383707)) (node (node (lf 149534722326536) (lf 107763145932836) (lf 149534722326536) (lf 149534722326536)) (lf 1414164371881738282) (lf 16040927463) (lf 7084261378811794538524)) (node (node (lf 48929945346069) (lf 127557845188696) (lf 48929945346069) (lf 48929945346069)) (lf 1035945575462789254) (lf 68727329169461) (lf 1294366)) (node (lf 127005875364007) (lf 121510599237781) (lf 3178789) (lf 131953610063926)))) (node (node (node (node (lf 80273610948740) (lf 1638472) (lf 80273610948740) (lf 80273610948740)) (lf 128105521160359) (lf 135804250415255) (lf 3473729)) (node (node (lf 1155085) (lf 134149948997646) (lf 1155085) (lf 1155085)) (lf 9002839869819446395028) (lf 778271) (lf 8264925050528321617936)) (node (node (lf 117108525670547) (lf 127555697705016) (lf 117108525670547) (lf 117108525670547)) (lf 12953559197) (lf 1049465172316979368) (lf 7822284264148849655836)) (node (lf 972878684850667656) (lf 13490495625) (lf 135805122822326) (lf 100067101294636))) (node (node (node (lf 11074183301) (lf 91268592222216) (lf 11074183301) (lf 11074183301)) (lf 15772016811) (lf 48934106505241) (lf 3375457)) (node (node (lf 10537246853) (lf 127553281785876) (lf 10537246853) (lf 10537246853)) (lf 31339772813353) (lf 1892581) (lf 131951059927056)) (node (node (lf 47830836387863) (lf 101166076067876) (lf 47830836387863) (lf 47830836387863)) (lf 12953575599) (lf 16980484269) (lf 6420223629252828135454)) (node (lf 122606218043535) (lf 1810573) (lf 16107962560) (lf 6715425586424339398702))) (node (node (node (lf 11208351879) (lf 108860778528776) (lf 11208351879) (lf 11208351879)) (lf 1071961176664260774) (lf 778333) (lf 3211639)) (node (node (lf 96217938911367) (lf 135249997512726) (lf 96217938911367) (lf 96217938911367)) (lf 106115288703129) (lf 15638241445) (lf 100065759117336)) (node (node (lf 100615985488007) (lf 135252279214136) (lf 100615985488007) (lf 100615985488007)) (lf 14295834821) (lf 16175177961) (lf 105563719991326)) (node (lf 1026919682631073957) (lf 16309199059) (lf 3293461) (lf 109963242962996))) (node (node (node (lf 92919001325701) (lf 82472767504396) (lf 92919001325701) (lf 92919001325701)) (lf 93091568025198314593337380) (lf 8389369885) (lf 83572547584016)) (node (node (lf 10134659219) (lf 1359910) (lf 10134659219) (lf 10134659219)) (lf 1564851) (lf 16577847527) (lf 92369446043676)) (node (node (lf 10330573028832560988180) (lf 135255903092846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 57729259987013) (lf 139104664576181) (lf 98967321215016)) (node (lf 1035927981128999046) (lf 134704470204565) (lf 3162407) (lf 109964048269376)))) (node (node (node (node (lf 4630585349) (lf 138552693194836) (lf 4630585349) (lf 4630585349)) (lf 828755251310133384) (lf 135804653068487) (lf 3195205)) (node (node (lf 86321394720907) (lf 118756785979406) (lf 86321394720907) (lf 86321394720907)) (lf 65424767508519) (lf 123160269340830) (lf 98965710602256)) (node (node (lf 117108525703317) (lf 118760544075846) (lf 117108525703317) (lf 117108525703317)) (lf 16980091061) (lf 16040960235) (lf 9298059818845317169180)) (node (lf 1279072875734867988) (lf 15638012041) (lf 14020088509751603462204) (lf 105564659515436))) (node (node (node (lf 1105927) (lf 108860778528776) (lf 1105927) (lf 1105927)) (lf 11068532865973856059404) (lf 53332287234073) (lf 3490145)) (node (node (lf 1171471) (lf 127553281785876) (lf 1171471) (lf 1171471)) (lf 31339772715033) (lf 1990887) (lf 138548129792016)) (node (node (lf 87421443301523) (lf 101166210285606) (lf 87421443301523) (lf 87421443301523)) (lf 12819226783) (lf 132507192090799) (lf 94568603549726)) (node (lf 122058542669966) (lf 1062970471896088716) (lf 3416479) (lf 105564793733166))) (node (node (node (lf 13356032135) (lf 130851011411976) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 1810643) (lf 3219847)) (node (node (lf 783713206245908618) (lf 118757322850326) (lf 783713206245908618) (lf 783713206245908618)) (lf 864792845495992472) (lf 16443547845) (lf 109961363914776)) (node (node (lf 6715326495144419672198) (lf 129755526299716) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1630279) (lf 1990771) (lf 9298113863140357341214)) (node (lf 1368103) (lf 1744981) (lf 3440925) (lf 131953475846196))) (node (node (node (lf 6198790635083801870468) (lf 91268860657676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716973740181) (lf 15101304989) (lf 85771570872336)) (node (node (lf 14161207443) (lf 1507384) (lf 14161207443) (lf 14161207443)) (lf 4362575925) (lf 16577781927) (lf 94568469331996)) (node (node (lf 101715094462613) (lf 7969885260326791331908) (lf 101715094462613) (lf 101715094462613)) (lf 57729259986953) (lf 139104664330421) (lf 8265042157312772997160)) (node (lf 22542605918217) (lf 9002984002601856041108) (lf 3457325) (lf 116561118134336)))) (node (node (node (node (lf 4630683653) (lf 1835104) (lf 4630683653) (lf 4630683653)) (lf 1044936279962468488) (lf 8191327264458147414166) (lf 3408207)) (node (node (lf 10537246859) (lf 8781623034677966864398) (lf 10537246859) (lf 10537246859)) (lf 100617327796375) (lf 1585320401457348696) (lf 100065222246416)) (node (node (lf 99516339626117) (lf 129756868477016) (lf 99516339626117) (lf 99516339626117)) (lf 1564735) (lf 13429788193594314408036) (lf 116558702215196)) (node (lf 120958896808084) (lf 1663115) (lf 16980517089) (lf 116559775957036))) (node (node (node (lf 1543626759) (lf 90169080578056) (lf 1543626759) (lf 1543626759)) (lf 1062944631225090188) (lf 119311441764553) (lf 3211625)) (node (node (lf 25840603750411) (lf 7969822183543728963604) (lf 25840603750411) (lf 25840603750411)) (lf 35737953443865) (lf 7047258181) (lf 86871619387416)) (node (node (lf 100615985504407) (lf 130853024677926) (lf 100615985504407) (lf 100615985504407)) (lf 175926223028280) (lf 131957436235950) (lf 95668115193886)) (node (lf 10773348923201055662084) (lf 1974473) (lf 3178761) (lf 116559910174766))) (node (node (node (lf 40134926016521) (lf 7305739390291907379208) (lf 40134926016521) (lf 40134926016521)) (lf 16308936883) (lf 1728715) (lf 3441021)) (node (node (lf 9346855575561) (lf 8560262110191096102934) (lf 9346855575561) (lf 9346855575561)) (lf 499755) (lf 7047274535) (lf 117657945423896)) (node (node (lf 7896026205551422750854) (lf 118760544075846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 118210990497927) (lf 16443662515) (lf 123155906297886)) (node (lf 100617059377319) (lf 102762974726248130400632852) (lf 3408159) (lf 109963377180726))) (node (node (node (lf 7379454317793767399558) (lf 81373390077966) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 103916265447573) (lf 2072797) (lf 6346436645261274316816)) (node (node (lf 46731190542357) (lf 1900648) (lf 46731190542357) (lf 46731190542357)) (lf 4094074925) (lf 13282128667113555558440) (lf 9297942725255005323292)) (node (node (lf 101715094446217) (lf 9076843028238220197958) (lf 101715094446217) (lf 101715094446217)) (lf 57730333745161) (lf 1103514964915290292) (lf 117659019165736)) (node (lf 57727112241161) (lf 65426915254343) (lf 3391797) (lf 131954281152576))))))
set_option maxRecDepth 524288 in
private def p16403 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a162758a848a330e7428c46038c060b02542c385052507b627c81ec95070a543b8401f803e09a40e04a8189b2074a53fc313138d29f608e89a494f704ec07c407d808e05ec03e4a79865e265220cc41308311526273854894ef136c0e94a75861a0d1c178824094e700a41c7807a94e3136c0e843fb80960fea537c11507cf0c54240819e87c30f9c1f04a6d85920d1a535c22f097529a620185828cb7275432d4a678902297a532c5c91309298e17681a094c3044407c4a5f861e067a2e6c331036115262a4850a884b1734497435b884a0d6a511c493036527261f7853c9317012c1b1465d901204d43ef4653873e0232328c5a50a21192e2a485108c8b025c007463993aa288a2e6c93303fa249a000c5cd00010d9e27c83668c6f0c144c54615890227221a5c3790695179630a85e48b9718542e546098c7218da2e3c64b0b8d1806329860085cf197417345b38c8a1942173c60905cd00062d980008037131400d4a17891e285a00ec2030039273e19789ce8cab0c2432a49ed80ae27b24e0c47f1381297617982f1054513de1e6841c848704dc00741dd89be13dc0ee423f847e0bb4121434b803e0d2a4dac4f106c918f619989b489ef18f427f429d853a07ae27b81ea8c4b18c41f6c65d0c490d2e25f834a86d3015c1b440f381e611821f2c3ed07c9199e0bf86668823105c20843e187c2118252dc47907e92966025836494af10c436c4667804a01f2303c6670c0e0b9a1fdc4eb07120d921fbc3f708ae0fea52ac47d0339294e26584e90a19294622f845d083909fe179824c84ef09fc13b82f4882310442304a4f8a6a208a503c177140d106620c8460949b17242ef4a4b89ca0a6c0ee461b899615fa212c6170c351026206840908c1108e211845b084927f602b89fc949311044f4c3cd084118b62ad84d709750d2e1ed834a8b8718b42e142a789ea012c1b342a5854a0bbc153450f8996143a463c0070006055a149c05106c90a3e14982eb051d20ee02b89e89067050424a842082bb0e34266850a82b305740058158905b20b441988ed0402243a419c205040e2392416c83b1066080c41641cd805a0732453c3250916286a451c8a3115a24340b288ca9147231c453816b1145231e0b68167118d160607781248afb1604259857c948f19842fbc64b0bed291626d81d487cb0f94230457b8ab615ea521c55b09ae15ea520c2e9147f124c0db41bf86660a8200dc01b046206fa277c55b09dd28f60778126946f0484146458f810a03522c6c58d096e163a4ddc9bb08c1043e0878a36947713dc0f84a39865e27c251bc47d033d0f3e1e78562946b02140694a338452003a518c99505a6049232bc32f068d17a612d82f48b7f12d42df45c18bd2195c2e0463d896a18f2517c00b001a034a516c2270499189e3298626945700a41aa465b89ce14322dbc65b0b6e28a6318849e944f238c47f81f911dd289602380789447139c2854a2189e612ea13cc27905e915762ae8460803b09a4260801d0381287e0a08a1d892a06e22f7c3350bdd286e507849e94330ca409681a8942f0cac06081aa94130c8c5044a158ae615b425d4a1385fa119c2438a118942283e19e8a0d8c6e18e43084081804e1364141821303a501fe040800300fd282e31985d18ca617422e7c3e9089116d62da85ce87d70f8c1f5846094130bf419e46039406180a503c0ef02b518163228604940b0f34230463f89fe280c31f46198c5a1862501c6570bd1279627583648c57191431545dd93ca1772500c1c5001d16f62f284a10b7a18ea4fbc9f70bb927fe2dc85e093fb13e41b249fb81de055a4c6c477131927e618c834093ef199c31749f58216046c00749f3897215ea4f8c22704a50d0623e834093df11e41f949e793ce12821b4c4f906d127b627c81f093d70f341fc461d8cce18722e6c6450b99185e32b861693d313e40f746218b9218c22dcc5b90c4117d632e85f493cf268431849e58cce19624f1c48113c30c3c0d04629861a271a21dc43b0c2e195c314498f8902263a4efc483063a06824eec6010ca6197a4edc227049d2766274850a8a2712bc2c545118a2212bc28949d7896e12e429d49d5895e12c429d49d38bb6198a4e8c08f0a36271a277c4ef0b1519262dc8648936f0c144db49cf861a0d1a4e6c2d3068d272e1678992939302bc0d049c7844e09024e2c39f08c1270e176824e93830c6c297859c937f011403d800501a526f62dc85c701c5175630685c98cba17522ddc61101c616ec2e449bb81ee06d22ffc65d0bfd26e607d856507e926de237851d0b2926d612d89b3844e0c4c17a49b188de065a4d7c9a10c1926b618a8115033d26ae0ec88ee93530b2c0c7465588de164a2f7c13f036914fe265850a8a7b135c1aa44b58caa17ba06cc53d096a14fa06bc0d700120362309c5bd0c2517f62de85fc8bf3199c2fc49a781de003a4d2c3cd07e9268e1de880e8c8f15142ca86471343197432d499f864a0cf44cec1ab1337182c4ccc6670bb9178e31c85e2932f023c1204995859a264e185834693230c4c11e498f8166263618c81a08bb716ec2ed498b8126066407185d50cba17124c4c4890941261e25c84b1063a120c0cf83410b3a04542bf4341822e067a19fc34105ba0cfa4c2c46905f6065a4c1c48b064a06a2252c0750321128e252844f0945) (ReplayFast.packedGroup 6 0x27c3294ba1891e02ec5d045978a3a165a5d4c43f079a2e9e1a789ee83a30a2451b81d083c7078c1284ba5879a10fc0a7c479069e0fc20a4c14f0292003a5a4c329169107be129824d09e607ba502c47914092df600180d495ab2b545234ae789020c545734b358b922b7a08fc315023e2df2523c2f9067928de14484d90519165e1838237148e165a172c22505c922660908a37051e097c59a4891913208c44484ba388fe149c2ce49cb88fe167249dc04d02ad06e619881b682a712540a981b885cb14d417248498662272a423c203127520f6423883d040621225cfc45507e52abe05e80e28bab175419d493388da2e7a493c48315a20a142ce483f907e24cc5578852907f20fc0ff8205124d2e8619485c2973f03fc0cb4b9d808a01241264b9b82862ada41fc83f03f221125ccc30913612e5e2f085c7017603925cac54d0b4d2e4e12d82a0972306d402681b6848b23bc44082451205163e2c781b08a87247c490854312392e3e023815a971b008c11d4b8b809207ba292c2570521072e29281ca97130fe41fb83cd08952d0e23e8b42970f07ac4f681e900a6108a5c2c2fd0b252e0e1628b189703146c11b4b7f969202ec4de4ad5962a2b52552c31715492df60e3828896f715dc5a34b7993322d225bbc045009a06225bac17d03692dce1928b4896e305141af842296df115c22f83b688c7118c4d6422b84560bd2121c13d04852db6022807a833702cc0cd49bd937a17825b5c13715612da60c8818b008e01ea5b3c0d711012d9619581aa936709744d949d388de0c244e9819696af033c5ab4ae7823e2b9a5a0c0b906562d024e9c9d30ca92d8e0db8085169d0436086811f001d2d862ea833c96bf266c19e4a37862a28da5aec15103692d6e1cf8b4e96b304c40b74b57819a003a2b1c25f0ac50b9650b832b05c92d5653582f496a7175419f4b5184be0bd25a2c31316892d3e0da81b7009a03525a6c00d02b52d2e24083b103412d2605d848f03552d1e1a7844707ed2d1611e827584ea0bd25a1c121034514661158518968312340d54b3f863202cc1204b3d8c260cf2549c31515252cee09a848d03512ce62378ade966f26dc23789d315bd2cd60e484ba9667045418a81a283970c4c0e58b31844e08f2597c5370a7212ea577c48915dd2b6e1e68ada961712345854aa7862a2a9a54ac30115292a1e1848a86956b11ac55a4a9388fa2a4a596c331147d09ee187834081e309ec0784a71806629c21b3c05706cd29160198a4484df0cc457d423384de08ca550c30908de17244d0819715421952595c46b01fe0c240cb4b29862e04742bb828c837f077c0df4ae989022ba2593c46d15bd027618c809c964b078c29c89da9647121c234849e8b8706ac2e180e496430c541a04b1f810600645894a8b86662a2a543c46f03310ece24081a0874f0e9c1d9846081e303c45434b1d808e03bc0ba815a963704bc098874883bb0a540ee44e789d6139a00fc4c7003d279e4f385949633051c0c54b1793360cea0f6c05703d92c562fb860e9627000408244e78992139a4f9c3970a21083e276820e8a6327cc298420f841e1432588c0db01d5154601781288a2f145c51044e78aa2142a0aec4e702b92c3e2458ae2961b0c9419d4b0b825e069a584c4310d492c1e2348a94960b277c0158ad082a3052c0a8800e8aeb15bc2ba84ba96070cd424a8153036912de25b84af0afd2c062348ade95ff0cd409f81b095fb12540a081b295f712540a081b495f30cd40a781b095ef11a456f8621093d2bd62448af388d22b7c578c62109412bbe05d81ab15db27dc2514aeb8946038c2e5c5cb0c75017e02f80e695d3135c4e4835515cf02bc0d14ae588be11742104ae383562b864fb849e95b7110456d4adf860a024c0cc4ad189062b4256ac2f915bd09562418ad484a30954178825094ab045c52a4ac5862a2b1256fc225046d2b760ef82a495b7045c1f94ad9828a063a56bc47713592b5608a8ad095a702ac4ef4ad1863a067a567c0ab03392b36197824e95970f5407c4ac9865e2732563c30f14d9197e02781e88c4f189c32f4ac5822a066a561c4d503a117f612485fd07752a8607d8aa08bf70cbc4e542e585ca09222f1c4d5039d0b962f185fa84df0b941374ac18bf2092255fc1cf157b136426a859c957702ac4f1455d874a157255cc31d068127762b389dc8c4f189c1ef4ab783ca06fa536c32d14d92ad618185670b25029616383468133029404c800e9567134c1aa498d935e165204ec477131a067c015809d020e003a4eec30313ba164a558c3d101f12abe0fb893a955b13540e94aab85a6019c0c74aa9861211bc28d8594954f04541464aa583862a942cc823c954b070c1454aa3879a107a054c0a913bd2a862b2828c953f04741464a9d8a562a6e056824093ff27fc1dd4a99892617ba54bc4f506c115762ae857e952b03f40cb49dd93ba09c2549c121033d2a4623b8a5e8bfb17f43114a8f89ea2962546c32d0586264a545c1df0499269e23b89e08c8311dc0d045c38b8e17822a5c02703a113fe02689a689bf170c32084df09fd136e18783468817136c205415d8a960572544c495036d2a1e2af826489730cb44e54063802e018a258c4b9096215fa205c03306a9101e205840708c10d2625f8348939300c44e442818502074a4f2c05513c9)) (q (ReplayFast.packedGroup 6 0x2dc12249db80b6039213ec32f13b504b6096827c92670c144994847877e11322e1c05b0b85109659a863083f310940fc81f5108d30e60c2817b084507e649b81f9129930de16489ce985730ac5834c35861a2732530c0cb14c130ce1928a46867b0c8c19e45458a8a128a618c9bd035530be2348c1d85f63072506c46705fa3072434ca0d06752186219849d0c4224ca31bc4690c6d217642e886910c12cc62948b30985b0c740d14acf861630b24b8c481159d217642e837706fa25c2616c25b05860a32615c62109452a2605b81a6945b18c44d08ab491af235c4af49638922107a498c331151121ee4b18931046221ea4bcc32f145925de19b8afa88ab11540cf486b92ee0dd41bf837b12f1219e1b6837310cd0d6e1bc886a84fb122c194827c86930d6c1a44a61866e06da4e9c2c514c125ae2b280fb13a5235e4b5840511ad199e024866697f7037c0304b9f879a2e7c551486d90da2fea614c577153d309e183851d08ce165254aca991529246e014853c8ec71d8c39848cf919e2324201891a919f10041ff88ce8ec713f43b14c25868e0c442d34c238932169a140ca5b005e0a02031c37d00c530861de840a983f0124106807a853f0bcc14f4c1d864a122c50842e581820b9260dc48b08ce2fb260bc0bb17dd03fe07f8b990c42306a54bc493066206d22b5c2830ad5105e20b8a968c87305c3214c1b88522c8a60cc4911545305e30c834c982b11e41f84c13815a08fa18cc33106313046096832904e92696238843d13492a7e12d82c5153d303e1868a6c931b0bf428e898d148d15162a286490c6930362348672981728342514c0989d60d82603c52d0ae616724ffc0c113fd189e55a85670c4d2546180819690db21b41be837712a13016309833e96f704745bd4b5d85962d725b5c10b16d5083e265820e960f0c04583423385fe08ca4f3c46713cd295e21b8a5698070c1c2c94c01860a06625ffc5c912f515c6084857097d302e45f4467d891619f2550c5c9150e023c189824105e62a824cbcaa1150e0bcc4cb4b6581722d925fec25b02bd09f613e84a092eb18c425049738dc6217e21b880e90bb21741b7885e90db25541b8896090d325cc1b8897490cb25dc432886910d92fee429884d06de213a22cc45f08b20fd25fcc3170b392e4e506833e8e2f120c2ce408981120bd212ec46708d21c5a0e8c00704ba04440e84b43862a2d0a5a6c8ff040a238a41ec3d110792b8641888ff03fe23ba1e7c25f079d29ee2948bb092f70bec0cc497792ee25ec1b8897c90d30dbc434497786ee0df44bb46e795ee1b9a2b8c3d50ae129860a38b92933b13341aa4927862e249a3fac46708ca1fd24a1c99b148d24d617d82f90ded24ae196832f13d924a63aa84290eb5210e40e8429103115d618b85750b3921060958274894b0b4408e84a48cbb10ac32e40a7814e003a41ec25d14c115c612e8a7a851715e414543cf8ae20f3a404cb4d085a10dc404471d88ce11a4232871c9023009414847498e9a1d2439846dd8096009c03d427d93ee06a213ac48b15c206a2103c3251339080613e827483bb01040ee41fb83f6081c10081f9040a20f2103c1fb040e07f441e4201908207fc49441fb83f61b740fa820110791b764a181f710c107ee49a892b03f6210a36cc8110dba10a436c4bf785e60bb41484bbb97761fe2403c433086e201a4d7c9af067d2c2658486a697eb0134022818c97e71af4219875497e302ac1d94bef89160c945f6c4a113ee06aa3a4c2b30e912fae58b81aa97d30cac5874bbb88521fca571c48b064a2b8a5a6c6dd08561b5a408c42d08662042345c2f905fa1a2a004c00916992ed6005800302511d86192876095b7050c0f282a488fb11f456d493b858e0b34132400d801a24ea5c7c8711062037c4404b7d800a2df2069c0050006034a068cbb5171d01de0138076801b003400580d08ee70c945bf41c785a2071c0378216833b06f43b941138902044c0ce4b5d82722eea18cc49516b9066e18c819a8ff70ae43fd4be7892a27a25f2c1bd11c52f8e17b8270833b02bc0ce478985ee0be43c44bdd8bbe03ec5ee4be1879a27ba5adc45d16b50b9e11282ff05cd2f7e2958b3e97bb17fc1384bdb95a22c140934bd9841208ea5e7c1c5179d129622384a497af0c6c17a4bd188f22f441db44d789ae15fa5eac00d001603525e9c35300692f461a783c8979f02c411d45618ac20f541324bcd863614bc5d989c0978f1fec5e387e484db03ec1364bcb83be0ccc4ed4a9595f61632052c32d0149175615d85d515292f260e280b1047d273619889cc978f0ab43e94bc580ea06322ddc5bb067d2f0e05d8b0a9783156c2c543358a6a0eea0a9c33502a52efe2ad84b70b1506fe0df8a8a977b02dc12641bf85e606fa135c30904d52eee13081be8a6302dc54544d189a214c214fc29f049926c6267823e84d717244d089b104d61952236c30108da040c0cb446f88de040c4ee4bb986420cea4e8c30908de17244d089d096770ca459d49d1950e27442ca4bb78b92065a53bc03314ed2ed6003800b00ed2ece120823d0ad700b45404569974616ba256c56b095a15a211ac2f9046908de17c8236849f094c127804f14692ec618b857708f616725d7c353024627ba4c9c33713250a260e88027051128964638a24975b0c2c32b4bab845a) (ReplayFast.packedGroup 6 0x90426c855c85af12642268b0315b20b5a354c7d90d5220625ffc141092a2ffc4194bed89320f223e3c46d0ce51aa6236872a8d331d643a3876908a61afa33ac5c91342318433a86a908da1a62365c02900620622329c6530142003a16bc2d70d962432367c48b17d91b2e36786cb0fb91b3e36587c70d9d318634b8ab50d4d19b633686a68ca7194c007466d886619b262ec46708ca1aa2613c0bd0f71301e62884a28d9b0ad436882ad0d990ad615a87c785761f1a229c10108a52fee25185cb01cd194e519865297730bdc5084b4985ee2ee24dec14513792c9629489c695b31b8c2198818949b0bc45c88a32836f125419b81b7036a052c5ab4a0b888a2dc24dec13b001d018e222800f00c62b62210ca8f084116f654789e88b13122c2de88d684c7098c2c441278016000c09346d394161b4a103c0bb040d26ce19b8bfa81eb03d4126455f938226f426c831b0a4e271c016822703960cdc5408bd7164a157c59785190975265e0478c60931b17243188988911f035c4474661891216da0d6c137020e06b2324c301033118fe23984a708c117de023815e8b2b00a40c84547815e278a071c6350b8e038a26ec48113c6044c52f809f020e090c62444db931227dc5a444c18b92265a171c33109b50afe5268b0081cb017407241cb866e14ac1898227039629fc5a880b1165e26cc62e42378956244a048c467131a16546038c270a3a0b8c15f82bb0cc2198c2fb86490c1208dc11a85470946024426081c109ba10dc31f4c7196ae2eaa227c535089d3016318863b04d63012635c6110c8f18244c44149860e191a087c9e30c2a043c04f814918911e8631884bc88b30e6c1dd434f869e112c22c46d98db2112447e465f95e61e820f4c65f03d2014c2e64c55866e31540da813716ad03d607a8c6a98df2b4408389df160a312404f824298db0c8c5084c6b80a6056a60dc32b0182306a4a1c3251286285a634c56514b5315e1138c5698c70a0c4c84ae985f604d42468c5a80570cc424a802b12610d7e1af80ae876b0c746318ae9076a0a52633c14513be02be04f80af001d319626584c90e2d165628e859494c725c405584810226041c5314c6380622724559871687df0fa41f743b5876a1c5a630c52f138d2d4e24a89310662277c568802b805606d2531c1a105d231840d88b53027a298c1214c61818e030c0074c49866e2d5c0d84af9818e2be21f7c3ef1225298e22e8a6288ab124422a4c2d93ea003c1a983f297ff107c27a8292958315945d246d380b60af40b9444f817a0c8c244844f1422262416f8ac10c5d091e19381d9048d148629084ba88a710cc55a86270cc6114c30488da8d971b2c15882b50f951b2e36582ad0da529a623a859c94c71914531808c949704fc57f81870186031c4fa49dd8a5618a24dccbff0c610abe23582af04b227722acc55914d101060208a4a806700cc4dc4233837a08ca5f8c4990b55282618a8bf09337266c5044c298a6a03042278bee980f0bf4323c4670a3a191a25ec467131111561e6843d0841077625e81dc835b11540da408984c22b2a006c04d001a03540d680888e2f0c7438b4bdf859216324dcc283150126be003800302b50a0604082130501165618389af0b291886583862113712ede17d8a1a970b0bec305860d133217244c18167032d29f62208a7c90cf0dd4433429f85de0a7a0a1c43d02852cf62388c488ccf0c5c614420d841a199a291c47f180d146629185188cbb0ff432e4ad586462b52598c43709452c7e23387828bfb089c5ef444f8646113c22883bb0bfa188c16f8b3c90d321a424f44bf897e18ba54dc31b0a5e2a6a4dec31b166118de05e863685b7235c05c89bc82fb05f416d487381f62eda438cc6310e63184438494f8916286249bc4671709236e2198b1e91a7122424e4295890630b20ffc8db052a07fc469429585360a5449b48db929e0a5446d48d789162d92467c8cf11ad21d643b882703ee21d2071c0bb01c5175618085d48c0709a400e816d0c05081e103833e98c72404630c23111c529f62bb8a7c8a2f094c28b824c98bf14bc2d3486390ce218a62ecb5704a5316e58b81a898b3096c55b4b8b84162e2a146c25b058a0a3262bc52f167d2d7e1928b5f16c9315619b8a3e825f04bc216827498a70cdc06581b09337266c50b4c518b9603925b0c42d093d250618784770c8225040cf49ff890e2c7a4dcc42d1645250654b802b1659234617d809316c230022dbc4650b6e2ad2312c4290796127431283de89ab089c12689c709aa08ea27fc9991305137e2e489a1173226e42c944bf9332285a14cc9ff142d0a5614c8295128107fe46d829711a1018e0388069001d00ee25f803b03fe137c031402b810a00ac27f4b53836e0ba40d04adf96a62b7a5fdc47509260c740cf8641160a28fc0da808509fd00e60288362802300e40088bfa963f119424f44f797322c7c5434143892213da09cc1390286029a313c46b0c4d2ee61568bb8948715f452183f2989f13b41088b8a989b27f410d4c4b8aaa14422c4c4e90b1131261e6843d07e12806120823d010a2802053c09b014d1916051864489af0ed426b859c89ab135428b4c4781962bfa622c32515dd310e2978bb094cb299431849f181960cdc4f84c4185ee0aec19d4c3f85fa229a61ec49514c130ee24c85ae966b))) (q (q (ReplayFast.packedGroup 6 0xd1c06c85a70f0a146429789c1179a0bcc03b815503da0a741078423084e0e545c7808f0ad62d345fd4155855216142c38a5309761364513407782aa25ac0588b8f00ee08fa00bc1bf12621264035800d07fa169c0e18b8703d6005a0e1c7850a5e0c340e1820b068e0bc40e28bcc84171e140e182d9038b2ec411541c3872a0e4c570416788fe27042978445070a0e345298b7114a2108c1db813b18c1055e21987e0829713244d8412586ba13a4211406b837e0c3424c806b01ae2f545be849506620f242958b630b610386198826f16060b641a3406b801a06fc24c806b00fe09bc1e4898f0b42053428240798966144a035c00d037e12641e485a10aaa15340358ae103da0ee2035c931163e1db42c48730801b01ac1df81bf061a00341a3833101ae01ac19682f105de12642d380d9154a263c5e7852f1382146412080a1075601e41c383b880f312642d383fd01c201e422286d281c310fc0a5407984721b1a035c1bf061a00341a382f117da070c0ab81bf001a0c341a382ef05e20cc41968bed0b420c7c0b38059038a154c2a68b3f048208f405083ab011e082c03c800b00ce012c092825d084e03840358b3508ce11a437f425d973e1c7456c84be80f3035c03c8653159627d438e89890c5e2de43b3416782ae06fc006830d068e0bc4198832d17da168406b8b8f0aa6155404783ab167e087c058892b10da097403584270d762aac0b3800b024a2f820abc1bf001a0c341a382f117da055c0e1c1c30aa626420abc1bf001a0c341a382f106620cb406b8157038a011c512813b0ca5055e0df800d061a0d1c1788331065a2fb406b8b8f0aa615541d583af167e087c05880a1074a014c4de840902ae27ec36383d507e507160e28b8c8a0b1d9c2c487c281c3128c2e580e089df161c15244e387a6162a1d6c3cd0426066403c431989ea2f02109c029004a0fca0ccc04700962a8a0a6c46708d21ca20a5ca1506ba14141cc406b894618bc31889990b9201ac324866a81e327f454782a481130534044400d837e0b341a1800d084e03c421f83190b42154c2aa814b131e11e406b819900b2084c11f808f17f5066621384a30c6217243178999171e023c1d283ab080e21b412e866b150e066418087da86330034078843f17d903c600681bf05a6126422683bf01e1052e186849512622e440da814b16fa28cc50040f1801a06fc1a180f101ae0b4c24c844d059a0b1c1fe85a7138208e65df8017920e1ce400b40f1861a12544988b91036a052c5b18b7d14660c641d6824080d71ec45f48744801b06fc1a1898f00d6138c2a98555077e0b1c169830d01e2035c24a8b91036a052c50082f3001903c618682cd058e0b4c5e480f1042601e411f800b008e012c1d58a31173d03c61e68b8f075630544f780f10b02049417a800b04721aec10d41679262059a271c1bf05a608ae56c88fc80d7263c0df8343059a0b4c24c84e3079a0f245d3806b01ae2df424a8581036901ae24c81bf061a0b4c27183c9079a263c5d38ba506860b341638931045601ac1c389fb084613bc1dc422b879a2e9c5d280f1171e02c42c0812505ea08ac00582390d76169c10d85051429138e36480d70d9206fc1a182cd058e0c3424a8b4f16c608a404584e304820eb423046c997da263c0df82cd05a624c4363838701b20ee2363c1670d3311a463a416791fa2e3c5f9808f09161624250862f0c6226642e4866b0332065416e83010352059c36343b9920623ec1dc8880897f12fc2c48698897f12fc3644739817602f43a14319866212540da831901161022369c9bd031d1aee4f68a3b084512fe251862f133212fc2458a190f5e1ecc22987b4897f12fc39d456185ba09ca271c56105e912fe3a0873908a61aea24ec10108661b4c24e438b88d221821b5c325162e235a0dfc1bf10050d2625f8988807b11ec53e401786d60e541c1838b072620a44438885111600f42718017069125ae0aa814d0ca516c652682408abf04745d44055879a107402a89e8867b12642d841bf837e157c234833d187614ac53f808f131a25ea3a5c3210e950cf64b5855f185e0bec19e855f08d231aa19ec33d0e7d25ae0df896b039630ea4b5c55f12a30bec23489890c76184c19e87c28e0713ac211469786461f0a335c6ed11ae1c020dfc1bf0cd61c0c4b58469131218c42e4869712a119ae381866b12d611a44c486310b9231ca4b5c98f0cd61c42381c66b0f951a5e07d8ba88ceb262431885c908da1d52335c1bf0abe11a44c486310b92261407d8ba90abe11a44c486310fb2172423688188abf263c39542d7974a25ac5d441bf85ae1a844c782d7181a157c2458bef094202dc317863b1332184c4c1812b0d2e0bdc5a48b0d0d3a0aac15c80c10d0a06fc348455f85ae19ec381898f05ae19cc24c866b0cea157c2d746759612128c31885c908da1a9a335cc0d09121284318863b0b9219d43098b07079a2d2463b866b08822ffa335cb030cd531de0a9869c8e071a5c16bc803131e0b5c617848b0e0602ec17b899e85af0b5c3b34c7588ca1c6a639c46d0fe5191e32386628e1f11a4232870e98c302c432942d785ae2fb424c85ab0abf0f3424a847b08c20c6c2948495074a157c1cf824105e22d3a2aec7f70f9a11b438942d797e20b5c5f689c108fe0c6c29484950aba0bc457d455d847a) (ReplayFast.packedGroup 6 0x14e623384650ead13e6234834889df2bb450b43f981822c3a1cac1ab007e0e540cb438b858a051c2c382a509f2108a1a7c42d178627dc46942fb88ce30fa16fc84711f903fe3e180ff0fb10b7628d82dc824f28f4093858e8517117c16f41c983920a2a16fc479069e0fe20a7c427029e202216ec39b17a10b363fc842b0fdd03fe07f82fb1092200a124c6370f55091e215849a82ab10a438d40ff85f603fc0aa872b15762824388415581fe0bec0aa4193817a314446941559006055439585a109322a4c5a98ad9089203640c9415582aa200a111c0bd15d505563718c2306160554015872a82ab126440e842d02aa0686224842d11f905565498677017a301c02e8131877e1c62015c48114be00ac0d040ff81fe0bec09886e3100612642d0833102aa270429784ef1825055624484690932128431885c90f560c14499819701f6206423f857717620f041d48b88826303fc24c83c70b4d03fe17d86b50dc603fc09885a1100504c631b8131085a08e43d5413181b211a44c4862f0bf218dc24c813102aa00342248193949e24820aac0bd0c6e12243d3879f0a6a0e2c16f82dd049104c62bb8bb11382146c3d385350a8903fe35a84690c6e02f44c4862f0c6217e461180ff0d8a1b54372852b06622a8416182cd168a1b443608223048d03fe6118469131218c431b84990f5616ac4128331047210b4295800d08d2126407f8aa108f20efc5a2844b045210cc22d8b4e81ff2c8c31885c903262cac07f85390fee0b340aa40ff861211a459186311342164c2b285c9173203ec31985d101fe1fdc355877d159e04c43f142fb89fe0f1c17d456188fe15dc5d883cd074e27aa27fc33918750bee3e187d905f61ad2227cc0d09fe286c17c867085f7158411c854d0b0209542c58c43090e0c8c34c844f14220bec392458b84aa29ec24383230d3205c450845818ac215340068339093216bc24c8a7b0db115a621584690e2915862a685610ad21eac0e286110c1226242b5c465103115a618b857717622d0c5d1851b011e2b5422787a48ac30ce424c8553126a1a641784553862e15dc2b4454d86722fc229cc79f16721c7a28cc8190e562c9c3d54513897a1cb2286c60904ad141639687ad16021ada27fc469176d13ce23c8c2c827304e408580a6839b073426f40f985d603e2278c18f050a0622277c2831849098622083cd077e1362085c26102162ac2271c5771749137e52285e3076d12fe25f87d2846b08940e28b1504690aa6017822084ff09fc154402f863a120c55e802e89b32ffc57e425f85e6097c28b44c180e60b2c5254099813203aa25fc7fb0f01046603980ea8213042408c800e8967177459d44338612137a1b0c43306c1121647e88ff06f223e2219c0390771109645283db11f91076432886b10c50ee627889fd04a10e5607684f6871b05644514385845a003a1aec48716c10cb61918c4085e31224636420984122ab215ac2b5067d05b6116816c856f0be417b878a82e30bec3954131826205c20b5cb05147a2b42097c32b025d016e02d8c0682cb0bec234848b064a05ac24f886902ca09d20b8c05b056e05c2151c42509450a7e5c9898883c714e40f1421d83be0872117c1df1516094411782f114b909760ef8add054604ac544829e82db0ccc2f4416b85f605b412e8b0d0ba605ac27f416d930a0bec12e816d16190bf661986f285e3161c29d41498a6a052216cc6c308661e7214ec751086e1af20b1c831114a058c4624295942e1bb2139c80714ae1b5a0b2c16514c9059e39c816684cb0ca4574425d88d22e12115c4870455095e21489fe83fb04ec63341dd83fa0772120c3250e9508f618d8b248473003440e422b88ca189210fc32518b5083e101860284170c6c294859c83db0c8c192874283d7119c17e886883cf11a417d886883c310cc38d4155862605520e9c7ab038b0c8c523402f83aa00bc0168294838715dc1fc403b86fa00ea0aac9a102a9059e0b3867a837f304434f419589d610720b3c0c10d21055655484c0801b003435a412598ca142a070c4e308450286092850c80d7141c25d400d837e0034113832f00d609bc05089dd049e153405040b185a6087a050c499037e003403580b104de028413e804f146a005e00b8628814312640df800d00d602c405b898f0bf609bc1978227061a14cc2d3801713822f34314823d0aca13645e782d3011e02840dd89bd13ae28d42bf8051079a110420f8bf5090a03ec17a825701c2114423486ed0e0a0eec30f86230bfe179413982dd0355038625086310b9217fc0ca86ed0e0a158436740b19472153451c897909e617ec113830d0b4e275400b89d713822f34314823d0afe2a2c5e782d303c202845c5844113ea26f40c6406b837e003419782270932005c314806b139e2c0c54682c7049e2f345ca406b837e003424c80170c5202c4113832f139e06dc127854d002e18a4113832f049e02c4186823d0b4e27545a281d3041225e4517806b17ad01de0f384ee80d70cbc113830d05b209944eb827d049e2f6200bc52b18bd003603583bf037e005c13780d700d61114006830d0932169c3c289c102ce29b45c38a2715c2009c54080690ae2194a00bc06b077e00340df830d002e035c5ea8b7d092a0cc45b180e1149a0d1c100823a802f1264035800d037e0c3400b832d151a)) (q (ReplayFast.packedGroup 6 0x19ec3a68adf0e6d056639a86e70cf1055e59d89990c160cfa0a8c0bb0d9d053e2438c170d3a1a2c098c135043d043640e810d085224a45dd8a0d102d04362438131021a1fd46228c5c821b121c098849f0c5e18ec4cc8613167604343ee41318a72127c31d8613021a1d32096cb1f0d0a1cc460b87748213096c5cd816d0211048e03e8bad17e20954062410d821a0cfa090c9850ce504363a482b305f61fa2064c07d01920434088cc53027a04dc62380cb066e01b40398110821b032403e80d198a604f409b80cb014e03aa064c07d14de03163d5872b15ea1ad204dc227153501f6371800980fa0c4c133812f044e002424c809b153a14ac0068991018a16ac113832f04022eb2062c2270a5626441898ba3188618f4141828708920e3204dc07d04ce04bc24c85a7044e16bc4e0852f18c62eb203ec6e300fa2a4c56c80c480fb026c062807d00120a740b2872a818b099c09780c50916026c0b283250192119c0f58c1115c609d415580b702561cac1f38bab021a31643f540c9818a026c0b2807d04ce04bc3958a9307ce15ac0b2872b062a304457180b717560434245849f0c76184c19282750256032412d8ab705560a144348ba305f21ea2064cc330f1d026e04d8802816b0f1c33d409b813602d4216881d15b2048442f40b5951a02d4062846718221faa04dca8d019210dc06280b500fa03440988479086e10b42138467103a0f3416b843301361f7a068c467025a055a064ca8d00fa02d4062848b08ce3044386879315ee0f1c0df40c580121d9a05ac58f00f9026e2ef894e80ff1c1c05a878c80fb12640b7814f093201f41e0880900fd01f60ac847909320f3403e84270b4e2ec42bb83a907e1023611680c5073e026c046407f8782112c47e407d84ce04bc24c807d14f216ba03ec267025e12640ac814f001201fc2d3830b065e2eb45d8852309c60aac288807d107a06bc07d812304ee08b400780c901a201641068151094618cc2e881730d8106be2bb8bb108f20ea44f5407d9762138c463807d035e27ec06480d0835f15dc1e68561081a296a0acc14f02b20f04139416f951a16ba0acc499089a0f040a74151944e152c570414f82a2053c24c85a702b220740b1c42d0dc5056624c85e2829f05440d78499001201fc546881d02b205bc2d38bb1092e053c1d183e0829f0024133812f0932054403f8a79151a06bc40e86e30b1a05641e785a717620c2c2918577065e053c5618bf70a2e02dc251862f13322c2c3b3414f8dc615dc5d8800904ce04bc069825f029e058a0d7c1510932178c2d34151893205442d7416f91962c6c371415182de12640a885a682df078425186310b9217e20a8c267025e05445d6415b90ca1074435886706b5053e013881081eb078c18a80f5049a094c29b8a210af22262088c38503dd01fe2a985aa8013002403f83fd02220efc40488fc8223002403f83fd09320efc22540f585e6072453540b5860a11a40cb4009893216bc133812f0932002405a8337049611e441e8b5702460d4c0da845b0386169a05ac5cd0013099c09780b5061601fc1fe8267025e0cdc24c8009132a135454685a7135e03d4125857717622b0c1488b1d01a30ec407540b5819e06bc185807f07fa0cdc24c8347151a281c0ad824b0b4e11e42bb828b13750026133812f14f20c2c03f848707fa099c09783370932092c549811105560b0c0dc85cd08b6169c2c6812b135e002406885771762310c29180b51586158c0a78517171e0bcc6068291093e03ec503863300a61744128816f0cb62b84334424b80fe0ff424c86d882a3278c1d889268223099c4c9812e81eb0bcc07a407f903a147c133812f14f2099c09782d9019a092c06781110a3e30f403f8495140a11e419b83a1074a06d4066830b02a2195c091827913d5092e133812f0a3e30f4006830b0056092c0f0849905bd092e133812f049630f440e424b903a092c6114111887e2ea42f48111001d092e12582d99262147a125c4990792138c28f823904960c2c01588fd03c319b416c8af503c21ae2070c0e1083d092e24c8267025e0f2421383830726128c317861d0912092a13cc2830069092e05b847f092a0c2c19b81b50812103c1cd839d07460eec5fc85750a6613ec1258279175917e628c86b489ab032c19b8227062627c40568b5109a9147e61d84990b5612642a985f9077e09ca28ac71b15ea1e72261c4c30a2a190c28f45f98932154c16f444d889a23f22f4c3cd175d04be37180970f8603fc09787668b1f1684412412f8b1e2a4c09785e588d21caa2c7c56b025d025e04b881c8abf11a41fc41d387822022051c72702921cb204bc097078e025c2f287c30b1e074c07f832b14de1684051846902ce1b3a051c48b0cee2d944cc862f0a25025e0e985e50b1e1f0c2af8c23007a0b3c2f48571022a2b1404b80a30c8a26f403281868abf1f0c2c785e514de12642fc86030abe0f22301c71d069117e62c785e50f8629bc01e85e98d320d222f2c58f0f86306c277882515b2138c4b9412182422ea22cec59d0b11178e27183c8837f06fc33743f986560fe22c5c3c10b15174e2448af68b63122457986ec8b172064218880e83a7200c2c78c3b0f86162c0e9459d88ce119440b41d3942e266430581d28b1f03fc3b3458b878e08e214ec3bf0539160623484650dd1) (ReplayFast.packedGroup 6 0x28c37d401384ce004c07f876700fe024c0a680648127047c590807c80cb099c0098097012a10ac032807f0f8601f408f83fd02c2024c0848307016a266c05f40b5890e03d405a41099286200205fc3c1059902d63398b5f0e21024e1338013012e0254215807f0f860cac03e811f023a0f5c24381610212024a04ac07d023e2c8404a406580fe099c00987c3065601f408f811d012e0ff407f827b06160b3c05f8427029a043405a818b00e601940e88bfd0511043603f811f04ce01f413d8013012e02fc0a6842b06161f0c195811d07ae121c0b0810d153e159404980f50e5219cc60185dd1681024e3d486f70612024c32a410d84f60534215832b02c2043407a81510ce503d619583d7090e03d418286b30d4a024c4db83bf0d5d043621581af02131e6c2b28b46817f01f408f827b012b01fc0a6812080ff099c00987c3023e025c03e86670256025403f842b0f5602fc0e2860b13322cec5bd87de817f01f41fe810c812b01f408f8b2102562ec428d8577062e004c3e1832b023a11a438886f7044a071417c82350c16181c0dd852480ff099c03e811f164204ac33380130f860cac1eb8097090e0584587849f04ea02fc31786310c7604d44cc85c90c2604540e2870700fe300404a8108822b01f408f8b210cce045437a412b80fa047c24c85a1059e2ca41778c24823f099c03e801301fe047c0958a6f0dd504ae133807d0256056408f8013012e055c090415988c61c720abc3fd14de0552095c013023e01f412a869904ce025c3e183fd02aa121c07f849f0c5e266414a411f84ce004c07f811f0ecd048600983f90f85047e1338013012e0ff442181158026157c3e140f5857e2d02009c0130241024e32c86631332176c07a401380260f1c049410d96f60b32084c1ab035200fc0768b1281eb06a44cc8394812701f401ec499007901de1928114807b17ec2d74013807a01f403b811d00260b4408f8093021a042440e815701ea04ac23381650f5104ae192848b093e10ac0b6812b02b206a2095c42702562f1432e416d877e1e6a07ac157064a024c084881d00fa01dc009810d023e0b4401e848b0c5e18c431d89991342184c59d81ab016e16341e780f505de2a9c2b2893718661e420abc093021201f403b827b023e00f4245815702da119c400416d8372127a0abc0930212207403e80770026043413d8156821301dc049807d00260b442208108812700f42a6803d029a024c099c48b0941024e0498013091601f43178631133217244d0816d103a2cec09987dd007a05bc0b9413385a204ca0b9c07d007a01dc18585051806159454f870d16021a7a0b6c6310b92024c01e816d02df119c282416d80ee0f3403e84410c6226842e4803d023a14146348c02812700f4245817d0942004c03e82d1091618bc4cc8093103a06fc099c25b0666077c5ae8b9b0542071c007812b045a14c40d34093807a004c133807d00ee058404987a90c621724317899909160f5c3c98329035206ac37b803f026613da0b2c7e9167605664cc860b1865047e009807700fa12945f6403d80ee00f403e827b0932154a01ec0770916047c03e803d103a2dec25085690945047e08f807700fa00f440e8667091618bc4cc8b3b0d3e2bcc386411f80ee01f401e881d0916047c31784a108d21bda08fc07d00ee199c4cc81be822b18ec3098a46821b0b4418a825b16ba05b45cd811f001d02d60c88187084e210203bc07d00ee02d408a8970816b02d408641098ae2045418a8ae70902068c04f80af137a019c0c640c9815e068a05ac07d04aa01de3d5816f02e60564064816f0b0205940e480c9038624a403b824111a202d203bc07d062e0b14084828d0ade096c51b8333028e01dc5aa41c98192122457b80b4838716843a6417381921baa0acc4ff019205640b7c72b185e01f42fd880281270ccc049415f982e1c4a049c1df13a5004e03e8165002611ec4d680c480271ad403e816504aa01f40098165062e057c049869902e605ba0aac1550e41024e009805901921cdc375809316021764073c5c701cd06fe59d878e82bf096c162815e837309ec1df82cc835f1bdc3d4878f096619520bec46708d21be20b2c16517e105ce0a88af506521c2a0b7c4db0f1d05962fd807c82bf0424144415980fa17ec3a6414f94de01f2096c60b024726645b9412181921d9a009c07d02460b3c09086a1025a01f409182cf058a004c086803d02421f7419482550e1e0542090c12d091601f4086825502460aac192814f084e056434482f90676087c306812b0b92062407d812082b301f4009810d007a095434c8c170259053e192848b188a113a096c07d0026043401e825502460b3c15580c90b020592086c07d02460b3c5f8401380fa048c16282cf0556032440e810d062e09540098427025a053c08e8bb10aee11ec0c483f707ea29c426983d10522057c1778b7704bd053e2148155177609943f0412d8dd611a40b2401380fa0954167881d058a0aac0968577023a0f5c2c882cf058a0584133890511fa2294418817d0026231407681050b6a1934256412d890e04b40a7870f093e055e317899916761f720a7c487064a055c19f81e70c221434384412d8b02127c31d8613067e0562086c07d02460b3c16282ab01922074096810d152605340b2814f0fba136c35041658dd6)))) (q (q (q (ReplayFast.packedGroup 6 0x30743b340339536169a003c3c7000e11a400080830f86020460787eb10461f0c186826f139a00cc40e81e90a221e14063835903b213f41b189448107001c4a8880281030d243b34033861a0cc41a385cd027a04dc0bd8098800f0f1c611800101521c940418001187602b44e0852f1826001c1418a74800f02a405689c108fe14bc6098a9b0782036453a834304520b4c0408a8100661444075800700062dbc1db80db08ba09bc5ba806502aa150a02fc45100bd020e04d800080bf123c14c4053864a02da015c30f005500260b080088017099c097400588ca1272000c7ab000202d42458af30d6a0f0405a80050002122c57986b480030004005805e800b0f1c24c85a700a60004169805f04f600d40098311014a195c002405380a6308a039c8730c61014e000805f00260c4423d8abf0fb214443c281bd101e23b427e8822801709ec3954005800a002a016c9d503a9002e0398221042e13b40f8800b0006014c04185230a15001603983110a4607540028003005a2c4202fc7ab1032000401a801308ca017c07180f5018a028c0798825156a198c3048133016903ce18784650e8a12040cf810701e60b2426d87c481eb038c009881d104a01dc3ec40f38226278c04f806281c7028c05a80c513be023c23280e281db07f40c740e381c62622065ca0b015d03160518465018a122c25086310b921462062c0a3006a16c202fc01300be031423287cf101a191c55a40c5806a017c0518001018a004c017830f08ca1d443e785890f762b24065405f802610c402f80ed09161f642db882481db004c02f8431006a1d94330874480bf028c00080c5016a277c04784650862122c24d86350b8e017c5f4830f0f862b243c240a381461ad2062c01301da10c406287ce81db03b423282a30e5503b605180350026119433e849f0c6217243e3869a8147000455d80a281a312dc38b40cb97ca1de2051c8190196028c39540c588ca031438a40cb80261f62061c14713510006000880280db0b2c10e40018f5602d403680010d6901de516825680030f1c0008ad306790006000807701a20f1c61d40b786561ee2041c18f030e111c09440778e2200063958001016a02dc2348bee8003000403b80d10e2101de03b8c2f016901de37b80cb00da0004339406d825a30ca00cc3490f7100061e38803000230bc39540018002032c01a803f00321cda01fc4691311000600080cb01ea00fc06580f3006a090403680f905560ae42158733045e1d7201fc46918d6291a00cc0350c76184c0e2873e800301dc05a800108d2006425182f7064a283a00cc01318160bf2000c3d70916127c31d86130c621724192827515c60584061803f00260bf44c2897b003203b40828083000103e601a83c10ea103d601a8736816b00d43b3407780ee1fcc03b80f90e1e03d4009848b016a1f2a07cc0350e9903d603b8710819b0ab40984077819a30bc37b80cd00ee1a644c440cd806a03342c08675019503ce01a80cd80261d12065c0350dd5030e17b88a6814f1d8c3a8408d81e604a2032c47908c20e7c279403580ca00d405380130932207457e808d018611041e684950282107c5ff805101aa032c5d2839f010a13445e840cb88820f341df8bfe811b11041e684950282107c19b8a1f17fe0144066808c818711041e684950282107c52484f5140a0e7450a8ba5182a2ffc1d38a1d05d2272a053c065014e0d041758b6b14aa023c174811704f600d4089809f015e090c0d880b7008a061c15586b50b76200a053c7ab014e121c579872a814f00d435a409595e2065a046c9f5174d01b6234829e806b0194009806d012a20740328013006a03fc036808d0f8612243f5846704b20c9c3d582e70c620f04123880e80db11e42f78aff15f204fc260845d018604e408581cd001e27d40368bd2812b12540a08441079a107c41980f906322e92046c82500ca023404a8261103a02542d08803012a12243f5801300ca00d407f82f706460ab4053846910d210ac1df880e814f298c395409589fe004c032803501b203fc40183110a4627340f481cf0fd61eac52780950f09023603280130f8600d623c8a6118a6032c088808d01ea117409e8137048605e40538353006a046426f40f9879a136207aca6118a6023422d813d026e13ca032c0651031025e0898097026e31c41214097866e31240da8107035a116c07c406582120194137880280cb042403284810026207424488430796045407f80f5021a297c07d809681eb004c08a80ff08ca2b444ef80fb011e28a41e585f507da0f7c3d587c30aca0bfc11280f4821311940848afb063e122400982b7142104262448843023a1a5c2328108823b019419c849918de16aa08ac4dd18de1f34086c5b71009042600982b7143503d65c0871681a31a8457a8796818b263423640b595e211b2032c065018901fe24f80bf0c61019640c807f01fe0194051c46d0b9218c4232898880cb028c03f80650df9028e05187230e222bec18f8b0300fe03fc17b8013016a0cec30680bf8b921aa205ac2ad0e15028e03f801304ae18c431d85c90c261bec2ae81c50e01025e313882480cb025c1e38064812f01fc009847f0b420c4437b89cd157e025c1888a6c812f036407f81e90e4e1bc43868535012b06f40ec892c812720143ff81490f3101fe08880d080cb) (ReplayFast.packedGroup 6 0x2c8c31d86130c62200c412826b067d00fe18d847b138230ec291856d165e00fa02dc05300b6017c11c80778c421b8a02dc4690016000401a8b230c621724324808f00b614bc314405b801611a402d405f985611a433782a30d89016e324808f047a30ea029c0050e5500ae00287130d46174c3cc4009801630dc0004005800a014c00487d8800b014c002802b08ce0aec14f402b904a014c004800b00ee17f4017831d1746149c2c8854100b6148c1df856d10be00aa02dc05300ee058418e8ba30aca01fc0028ad90122128c029807700be0c745d185650016001417b82bb090218c431d85ff0c260cec04482e102a62f8c06780fb00b5024615d87590912040405b405f863a014c03b8ba30aca002400585fd005e149c2c88541103a10b402f85230ada00ae597802a80bf017c40c408980120ad203fc05300ee001415d82f7161a184430483bf10be128a03bc4ff0009016e04480c880572b441f483d707de23ac48f80e312410016002880300b601dc40e802b00a6114c40c87670606119c25e80bb0c6218d44d085c70b2615945d280e5101d01de029845308ce1204216835d0c66174403b834f0ece297c17187eb01f60aac5ac407780a6002c40c8093069e1d9a02dc07710050016002858f1005001604d8c3b000a209402d881d00561d9c245800b00a6315c03f88db1662203c3d588190fd62e945d482ff056209644a7856517b901fe029862f1332253c3f5405b80a610b41fe816109320c3c2408a5f11fa2d2c2e78716800b2094051881d00561d9c02980090016315c017848b000a0f343d582ff017602443c282bd13b6016c0de85c30b8a109c42f82e10bfe09b45d340058916014c004800b18ae00bc0b08ad9094618bc4cc807f103200143c240a38016028c05480930ecd02a61fe849900a605840d040a380a610b4251862f13322f0a04dc6b5157602ac4ef880481270c3c0874091858e077c10b807f00b22e5a03fc5a1065e0b1c0ef821704320974632839713b1014e06286e2807f14a4105822717962eca01ac001000e08e2005c7c3001603fc01a80a308a60c0c01f80dd00a602a411c881d0a2a01fc58385c90f4101fe23385910a2618c431a80bd1342171c072859315821c62029c03f0016028c01a80530056278c40e808f085a119c04d4053807e002c07f80a30606119c01a805305e2119c03f4053807e037400580ff01460c0c233859100a608e4178809280a700fc01a80a3001603fc229809101ba0c0c23385910932121c1ae80530c5e309c3ff80930c3a0cd44f380b305b9024606e87f7102a0c8c048879f142608e2054c6210e55028e01a800b01fe00fc06e80a3017e02a42d0872d0c4208e405a40a9801600d401f80a3015a02fc06e80ff015208e4124872a8153037424c84870c4210b439384a3017a14d43178aeb0a8a1874047851b015102fe015881d085a278c0478222816b2bd43d640ad807e037400580ff006a028c1338161015a1a644c4863104ce02fa056c33109020c3c4f18a5f0c2a049a051cc3b007e00d4005816101fe0efc4b984a30c6a18ec2e38613065a309c07287f080ff028c1df87f080bf0404115403f806a002c07f803f0e56017c03bcabb0d69017e01a800b01fe017c401832d0c1a1724583872a80bf126435a8ad3078e16b201ac6e3006a002c0008c35061a1e1453687eb03d226aa01ac007000208e401a80b5100500d601a86e300be002c07f85e505ee0bc202fc0010016017c401830d186a01dc5368787001607a44d587ec80ef002c003833116b6000407f84990b4214bc5e8808f0e5611a44c6864880bf002c0008699000e08e4243800d01fe099c421807e806b017c00580ff006a031436d8077156a1b7c332802b0c261b540e2898f0d8900d601a805f818e1b8a029c323177100d600580ff006a0bdc06286db08ca0bc201ac0ff04ce263c01a86e50daa2f6c0b58ad317aa1732005c00b0ecd00664c68b0680171f0c27c872b00a60f1c0298abb000e002c00c80ad01d60cac24582f7057603045f540198ffe14d402f8018815b001c05640eb98521f5a056cc290dc1026635f8747160e114c31085c90eb21d7431882d716621d4a029c7670f861ad446b89990c5e014c25e882480a703ac04c80530b4202b43db405381d6014c1df8001065625cc57786b480a7026402980eb0b4229ec24586b510062d7c61782f70e09026604c87c281c7008426140998d6a277c04782da80a71f0c35a805301321c742c4409980a602642ce87c28133014c35586b7018a002c33784530d35014e02986b501c6000434c8ad90131038e34c800d108602665f487c280a71ad407585a1029e149c38b856501e600040298ad90132119407140998db61efc3fb80990fa103ce0298239001a066c07d822b0d4e210c57740eb8ece1f0c41180eb11ae17842dc80b909161624228833481d71a4435880eb04720b9434640eb81d619bc21684ee81d700041a48465181a27e435540e382ce2c3a06dc467180a1282063c9f9000103164c78000816f119417b88db10d218c417085ff17c502d61918a12815b1cfc61786fc807f2c1c2e48631007d02a65e8853508b1029627682a48147017421b819281372abc2e588d281330bdc15d836a8107090c0d940338dc6001e1e0880f078e000424c8007044e00ca040c4691006)) (q (ReplayFast.packedGroup 6 0xfaa040c16111062224442888b02fe013c43f407f8faa20842b3881280fb0ee452c4077842a1442039c475000901ae199827e80c7140c035404f87b6013a02fc52d0a41016e1ff840111c1015e559853d1395014e1c38a5880a30e44515404f86f210ec1a5403f923a100448c4001800210e2017c477135a0022015c001078a207a004c02b078616a40158009007e2ae418e89df08ee001c40e8491074a11841e984d7088612144d14009800e2074015849108ee277c1d2846107a62ae418e8009005e31942bf804e8013001c40e802b0886167c0a08009031d00be01589df063a00bc027c3b114d100be0158ab9063a277c23b8007103a12441d2846107a6135c25b84b1005e2b44003881d13be041c221859f0a76268c057815b00a2015c1288052805f016c0158ab9096e001c40e8443092211dc568804f02ee0c744ef898f074a11841e984d7020e00bc02f82d5189a038202fc007103a110c16589a3015e056c02b883f0d09016e1de802a80a71ce4440404f8056001c40e844301d900fe003881d15a22ae40c0817518ca00fc2a7871700fa01fa01fcc6500ee0202015c5ab005600fc38b854f0b5d00fe55c802b007e12dc2aa8124807f001c40e89df15a2041c0158c650b5e153c28089870e2e12ec2ad80ca805716ac568802b03062ae402f83b5090a00fa015c00115a2041c4c7802f13be001c40e802b16062bf45e380af008a016a015c00113be023c4c7802f063a00ac02c85af00c6013c039876100a62e8a031cad10056041c4ef8067015d00ae003881d01da001c40e898f15a2041c02f8ab9076a2c1401789df09060aa4027806310ba101c043800f00ae07ec0154063800220b43bb405f800e20742228ad1020e277c02f817f06be022202fc007103a018c03a808280a7013c2b280530676183430780e700bd01ce03988e480c7277c5828ad1020e018c04384450906063c20c808987560e62041c04f11ed020609289d90e0501fe25b857f0ab62964211407d8a020e241c8842308fa2f042c2857e80ef01d4050407380021e540ce87c880db123c103405f800217fc2fa86950d0e08cc341405b844224bc425894d040a00aa029c0010f11013e00084be807f0004405403d91ee23bc46288ff090a0774482403580021f92003ca6f000e1f62019c49318a9001e002800700660c3c13d8ac9152203ec2d18035104a1fac40c82af0f0900d65638033800a0f0c0038033006a200c04b87670606123406687ea806b00cc0028803104a001c4d9876713be023c00389b304822dfc35a4033806616442d44033800a2a643b38035000a00f401989df0b5100ce41287ab005e00cc5f28784807b12340038333013a079411382f7177a267a01ac80113be263c3cb802f00662f943ba4033800e0ff45ae82cb015e019c5cd8adb04c601b2015c0010f01006600087a2802700043af4007800a2b5c3ec8007002600144a08591002f0f0c2d44013800a20940038a9907fa1634249826715a22ae44ef8b050b3e041c4c783bd015e027c01783b5027a020c0278051008a00240ff82170a2221b43ef400993be2b4408380af160a124c04f8083008a013c4c7802f077a2ae44a08a9905aa086c09283b101a1001e3b3800703da002424686b50026295404787c3017230c2009c0130f7a2ad409186588027099c2c8857d017220642b3888e800f00141e18006801b00043e040078f861d9c0028007104600244c789a7011e09ec40c856708d61eac1128596800f001c35a4009904a0024006801303da0c74320808f0d262dfc3a1401380020bdc39e868f091a02ec4cf400d8ece1ad405c8b6680130024412800b8b460012004c80100021ff42cf86a30e9e1ee4003c0b90ffe035c06c85351135001640f80018016000400980050396000403e803d00150016000807d00260c4c004859100560024233800100fa001c00585fb000a19dc0af86ec80130004009807d001617ec24c8007006a121c006805308d200242d78c43047a210c047849f1372200a004c053000201f400585fb0ed230bc40240018fb2000400483c1000e25ca000c01700120004029803315b1000600c801700020c34029802b800a00d40a684870002002c41289d112e9006600b80090032014c015803392e6058c11c881d05ae1eb457a86b6805700d42438053002e200c06d88248033002456c80090002003442140178012005c029858b0602001c00c846912e62ea403989888033005c00381d30011005e00b800900a60c0456c897302c608e424484690032197c3564017806a121c00b800106220014005872b08d2128431885c9132e192200ccba901f6025200bc009002e001c0298469060200640198b0701fa175c30088030576175417082710aca217c56c8ba5103900660038162802f014c2348019002e014c234802b006a08e436a866f0d9a2b7c362402b890e005c02984690fd6200c1908bb8802f014c00b8621103a2c0c0404017802e00ac01a86df16061afa015c00907fa002c42186e3007e000200bc053185e200a004c05308d2002458385c90c62234a004c033001200ac0298469006a2c8c31885c90c92023c000800b0932005c0298035164618ec30987eb1692200a004c0090057014c61586e28013002402d805300be01dc11c881d00562c0c61780990ed1017e02d8053006a) (ReplayFast.packedGroup 6 0x8e165803e802f144400189d88023001400885a300a6008a008c0050022005a011c0050886051c2be84f1170627240364011805600140178443028e16642cd80810106008c03f8011096e29644b140238052015a008c3d500560014221807f16de008c0948b1905960042041c0050886051c0c480c309e2312c4e48bb5096e0d940444081800a124423a8147079a11542b685730b0e12ec1ce846080ff0014221814700da13c2039c8fd1062032c47c405f828e110c16280f1084616141c583c300be12e42d4405f80be01ca036c14708860e2c1e182c501e214fc0594053887a12440a382c9183227a40c784f500a501ae32580030a91018e5378008806701bc01940458a22142c001c003002700ac35a40038006142428380dd0792133425784ab0026084452c88f511e602bc47840138956004c47a882f019623c2009c4ab13fa004a001c5070a12000c03584c9099a03741e4847300fe075c265806d008a018c06a406d895e0a4c06e83c909561334009c013107208dc05a89168027004c06580b9122101ae284850701ba0f2425584cd095e01ac03688851052032c444406d94b201b2035c5070996132428480dd079201ac39c800303ae018a026c297120d000e283850901ba0f2425581d70006133426484cb00c2013403584c9099a037428485070006075c030804d0006133c2668509095e085c52c873900d90136239804d00ff022c04283b6804300841a6407d928e2524057894a80db225c44980af112901ae5968a4114d216a2031c6390b5229a417489c280c30cbc1a386391385000e02d8215099e142400188fc80b712ac002404389521182020c83f0f0900de2398004806b0cbc113830d147209f412780d3138e08ec100820880370e841f2401991fa0ffc47d4015818a20d2009c837015e20d2008c03f00462da2003c0071039003605980310b29000e0218c09008601b4471800d09d6000c2aa850a8007004427583650006267442684c7004227f442289e51056132c42c83d90026006400a885a80330f6414d84e50ab2193c30b834c802721540a5882704621e72008c4eb06ca000c4ce89fd13ca0ff454280cb12ae23544498939002605a40fb801510f2006c2e08010802b0e941d78410802700544ab88d51272257426281f70536139402085f10be6280c2d981c10ab2160c133895b0aae186a006c04309d60d9401b89fd13ca2a1403688310196004c5f3845500320eac46a8893127200344ae401988aa0f5c1fe823f006a006447180150462224449e892511b2037c0fb816900c216fc020403590ea21dc43e886f008205a402d85f28027010c275841701320f3460a8a050a1e132c2ad839d00c62762006c29b002600d4060806b001901b6273804391f602e4057884d075223ec05c80af109a0eac4718855047e02e4057884d0756209c11884cd02ba215c270806d0f4a142c28884ed03e6211400d80430bce12d429a81da80db0f0c00c405b8c560002026c0d701aa013454b403f800a0ef401f80050122144402d806d00fa03242d182cf02fe06140bd80810afa2a443ec807f0e56025c40c8103118501fe03f8728810311c44d283cd1486115203fc817020622ba03ec18502f6001401f805b0b461244167817f15220b24155876f0dde1dc43c1825900fa11bc54789e90ef501f62488aa308de1dea036c03f000a016c2d1849101220b3c0bf8a91059205ec0c282ab0faa1c943f3882104b201b45478aa308de204a036ca910e4a0b3c3ea85a3092227a42be807f1026040c45c405b812200fc0bd818513162f7c02d88cf00d9016e01f818517be262c048851102f6016c40e406d903603243bf403f812200140bd80db007e288c06680cf16d900fe06d89f300da00140bd818502fe029c457891d00fa020c3ad803f01c60a9c483407d814e1d541ee83db1246246c48a406d81b60244288802b01460ea406d8029000a0aac60f83ab0102036c048818500fa028c0bd898b103a233c1d58029183e0ea4155835101ca0a0403640e587c60394162858c80db08fc03640e5855629dc03689c10b51028e05180d18122036c28840a380fa036c0c2898b016501f604880db0a2200142488185055601f401483a900560eac5398c1f0332020661080ab00db21c4513876b00da19fa03ec02b01b606140488511016627f402589b507fa069415589bf0dba020403e80a2816702cc06840a3848a289c0518680816702cc05b80c5122102ce48b80b31225038e48e84031199036e1de8004810712440418aa281a325544b080af12cd033e0bd8005019a124c0da833716fa288a066c0e9144500fe01f88cc81970dec40740c989fa203a063c37d101d03161bc880e817f10bc40740bd86ee203a05cc375101d02de1b9880e816b0dc440740b386de203a057c36d101d02a61bf880e80ab110402a405b80b602a2043cb33010d0146266805080e701cc5fc408388e2124422a83cd134a13d41f983650006020a032c435101d01561e6805513d204ec032405b80b6237c2028980815b089c186832f05e902ae610823e815323744be840312fd028e05d80bd0e5d017602e880e8143109447c409d949e1f0a04dc40b01330e8450240979032159c3ec4093866e024a04acb2d0009024e51f800481230f0c002408982b6203a043c9e10011020e29e862d073a))) (q (q (ReplayFast.packedGroup 5 0x1e40708c3902ea0a3c4718003016e23f2001c8b7129a09a43ec400180be000403780750006003c1d4809b07560d542578a59011221ec3d5400f879a0e8404340038006000400f80530056003c012807500ce26d4004806f012200840db80328043016405087550fc22e84353400f80ea019c4da806f00a600ac0bf8175004e0f54007802d012e01fc4fe82190042035c0b3809d1142227c062889c806702744b68959018a25a2016c06f00be009c22f802508ae014c0158063011a05d40bf807513fa0864143803c804f05d403a805f00a61082012c07500a6017c1e689ef02ea16f2010c097045a29e44e7802d1599007e001800100ea003602980b280071554000800300ea142c2758911000201d4001850b09d6005c0428053013205d41088215001200344af401d852e1f82006c907115623cc485829707b61f82000c0010092014c023804b00d2002405280b28003012401f805302c201cc03880250002003445e88bb117e0fec06288c0801b0ff40068909009e2432006cc4b121d0006029803f00e600940c580710012009c02483fd02c2003441d841b07f6008403d804d003a07e400f85eb0c5624741ed8000803b09a40278203003a17ac30288f50066241a026c07b122a244c107804d11e101ee45788ad018a22a2010c021116222d406288b28043239c476804f11d5003601388e9004a22ac029804900e200240068c4f1222131c479891703ea0f6c00f85ed0c320082006c03f00e2014c00640738056036c03d404980be014c0158049033229ca024c0730056029c47480490056029c01f890a8093014401580a71232014c0158029007e02a4101802b014e05d41c78a73001201244648a8311e502a61c78b68814f00a4025838100f5029621184e900be0382051c0371389027e02f8045002e065204cc045002e1c0a019c297058100160198004812f1694002408b98320012044c0ab0009021e31f8004810b050c0024083967a0012040ca95000901fe54b800480e73084002406d8ca2001202fc4910009015e21e800480a7110c002404388e20012017c4a70009005600a8953018e214200ac0a90029008e1cc8088802302a44b04007861e09ec4f18a670c2a027c0778a3d001e05140034009800a00440a38491088612a41e28043004603c458c8aa312c6009402f845f011a002404385a5075600bc0594043878a12a42218147031e030c16282c91896002402180530886062424889630112117c365808c80a7110c0a38189031e0b1416483c50012010c5da84a909220d942c38ae5011a1b2c0394043892200441e68b3d0742010a017c5110596000c00b80a50a15) (ReplayFast.packedGroup 4 0x7a006c007002a02444e7800381b2000a003c01d001e001c00680b114ee0102006c0db000e00041b3800c801f001c0118001001e036c1b0400f8002001c0118369012203640b0809d12da215c49f803b12b1001e06882d30122036c022863909da0184001c09d12050006048800101b6144400780010122036c28882d300a6026404f804509da0f5400b802b0006001c10b85510321003e53c80108003003c0488000802b0b4c01f400f80a6036c00a800f00a6062401b805f01b60e8423084130019003e007805300be0b24167800b02ee00844f480790af6006c0414021801e0d14029805f01b60b3c00a803700620eac1d083b30119003e00e8053031e05140c880ef00be151c06d80210236003a010c1290062005200ec2cf175a0046015801d0022024406c8095003f059c446401d81220272008c84901ad003e00780548013015c004400d8022003200bc3cd013d004600b80b90021005e42780b710a500364b3800d10a1005600a895512ce032c429400d817a245a004c05f00860eb2000c00106ae014c01b80db00060f34109808b001e0212001c003001200041ab8053001a01dc6278099002e05d4483807d01420074477400d800600041ab800c801f017c4de84150145000e02f805300520d54257853d08160144004800106ae)) (q (ReplayFast.packedGroup 3 0x244001400d800e200c0068825061e263c3d5851d16962402006c00d104a1cac0098b370f550036003880300261cac412876701762204048801300560c3451780d7139e02b44e880350b8a275c4ed893b0f09001e04883390b51000600086e2800b0064483400180b60004003802b002a2074048802f01b6262c006800f065e2eb41a382ed173a0014008804500d613b45664011806e02cc52283a114e6118410c81df0b1a233c07b85f6800b003c003832f002a0d1c1768b9d0002036c4c5802b000a29cc03680b2801f000400380db131600ac40e809101b2003c1988081013a25bc4b483ff12c9003e06c809d01ae) (ReplayFast.packedGroup 2 0x100061d9c00980050176123c0b8899e800b000c3b380130002001c4ef808f0ee5000604888231006000c005800d0001000e009802b0006058402d88fd01b6017405f80651062207400488188007000c19b86e312ee020440e809300b6036c01c80048007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16403 : (runProg 6 (evenMask 217) (s16403,get4 s16403 0) p16403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h102 h103 h104 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4725 u60 60) u63 63) u124 124) u127 127)
  have u81 := (R (R (R (R Z4726 u60 60) u63 63) u124 124) u127 127)
  have u33 := (R (R (R (R Z4727 u60 60) u63 63) u124 124) u127 127)
  have u97 := (R (R (R (R Z4728 u60 60) u63 63) u124 124) u127 127)
  have u39 := (R (R (R (R (R Z5836 u60 60) u63 63) u103 103) u124 124) u127 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s16403 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5750 u60 60) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1003,Z2198,Z3566⟩,⟨⟨Z193,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z193,Z193⟩,Z1347,(R u109 (R u102 Z2364 102) 109),Z4785⟩,⟨⟨Z475,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z475,Z475⟩,(R u29 Z1506 29),Z2660,(R (R Z5114 u63 63) u127 127)⟩,⟨⟨Z606,Z7821,Z606,Z606⟩,Z1848,(R Z2998 u124 124),(R (R Z5409 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5869 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1041 u88 88),Z2238,Z3684⟩,⟨⟨(R u102 Z283 102),Z7159,(R u102 Z283 102),(R u102 Z283 102)⟩,Z1407,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z4856 u60 60) u124 124)⟩,⟨⟨Z504,(R (R Z7470 u16 16) u80 80),Z504,Z504⟩,(R u29 Z1554 29),(R u102 Z2768 102),(R (R Z5180 u60 60) u124 124)⟩,⟨(R (R Z721 u77 77) u80 80),(R u104 (R u102 Z1951 102) 104),(R u128 Z3305 128),(R (R Z5496 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6795,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1145 u88 88),Z2272,Z3799⟩,⟨⟨(R u39 Z320 39),Z7242,(R u39 Z320 39),(R u39 Z320 39)⟩,(R Z1437 u60 60),(R u49 Z2526 49),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z545,(R (R Z7576 u24 24) u88 88),Z545,Z545⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2840,Z5233⟩,⟨(R Z907 u17 17),(R u104 (R u102 Z2069 102) 104),Z3352,(R (R Z5578 u60 60) u124 124)⟩⟩,⟨⟨⟨Z162,Z6833,Z162,Z162⟩,(R u93 Z1292 93),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3877⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z7386,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u29 Z1473 29),(R u49 Z2587 49),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨Z565,(R (R Z7654 u24 24) u88 88),Z565,Z565⟩,(R (R Z1812 u97 97) u103 103),(R u113 Z2939 113),(R (R Z5306 u63 63) u127 127)⟩,⟨Z968,Z2166,Z3464,(R (R Z5690 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5776 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1017,Z2219,Z3591⟩,⟨⟨(R u65 Z232 65),(R (R Z7075 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1354,(R u45 (R u39 Z2384 39) 45),(R (R Z4810 u60 60) u124 124)⟩,⟨⟨Z488,(R (R Z7434 u16 16) u80 80),Z488,Z488⟩,(R u29 Z1510 29),Z2670,Z5131⟩,⟨(R Z613 u80 80),Z1854,(R (R Z3046 u124 124) u127 127),Z5438⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6733 u16 16) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1076 93),Z2243,Z3726⟩,⟨⟨Z287,(R (R Z7192 u16 16) u80 80),Z287,Z287⟩,Z1412,(R u128 (R u104 Z2475 104) 128),Z4887⟩,⟨⟨Z510,Z7490,Z510,Z510⟩,(R u29 Z1565 29),Z2775,(R (R Z5190 u60 60) u124 124)⟩,⟨(R (R Z747 u13 13) u16 16),(R u104 (R u102 Z1962 102) 104),(R u128 (R (R Z3312 u124 124) u127 127) 128),(R (R Z5506 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6812,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1172 u24 24),(R Z2291 u124 124),Z3829⟩,⟨⟨Z332,(R (R Z7298 u16 16) u80 80),Z332,Z332⟩,Z1445,(R u113 Z2549 113),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z550,(R (R Z7634 u24 24) u88 88),Z550,Z550⟩,(R (R Z1735 u33 33) u38 38),(R u128 Z2871 128),(R (R Z5255 u60 60) u124 124)⟩,⟨Z924,(R u104 (R Z2081 u103 103) 104),Z3397,Z5603⟩⟩,⟨⟨⟨Z176,Z6849,Z176,Z176⟩,Z1321,(R u45 Z2333 45),Z4735⟩,⟨⟨(R u104 Z386 104),(R (R Z7402 u16 16) u80 80),(R u104 Z386 104),(R u104 Z386 104)⟩,(R u93 Z1484 93),(R u113 Z2603 113),Z5066⟩,⟨⟨Z574,(R (R Z7669 u24 24) u88 88),Z574,Z574⟩,(R (R Z1817 u97 97) u103 103),(R Z2969 u60 60),(R (R Z5312 u63 63) u127 127)⟩,⟨(R Z983 u81 81),Z2178,Z3489,(R (R Z5705 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5840 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1025,Z2229,Z3618⟩,⟨⟨Z259,(R (R Z7083 u24 24) u88 88),Z259,Z259⟩,Z1358,(R u109 Z2409 109),(R (R Z4823 u60 60) u124 124)⟩,⟨⟨Z495,(R (R Z7444 u16 16) u80 80),Z495,Z495⟩,(R u93 Z1530 93),(R Z2679 u124 124),(R (R Z5145 u60 60) u124 124)⟩,⟨(R Z617 u80 80),Z1860,Z3158,Z5452⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1114,Z2253,Z3759⟩,⟨⟨(R u102 Z292 102),Z7205,(R u102 Z292 102),(R u102 Z292 102)⟩,Z1416,(R u113 Z2507 113),(R (R Z4900 u63 63) u127 127)⟩,⟨⟨Z522,(R (R Z7503 u24 24) u88 88),Z522,Z522⟩,(R u93 Z1582 93),Z2782,(R (R Z5205 u60 60) u124 124)⟩,⟨(R (R Z771 u77 77) u80 80),(R u104 (R u102 Z1966 102) 104),(R u128 (R Z3316 u124 124) 128),(R (R Z5518 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6822 u24 24) u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1197 u88 88),(R u45 Z2299 45),Z3855⟩,⟨⟨Z347,(R (R Z7320 u24 24) u88 88),Z347,Z347⟩,Z1453,(R u113 Z2553 113),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z556,(R (R Z7643 u24 24) u88 88),Z556,Z556⟩,(R u102 Z1755 102),(R u104 Z2878 104),(R (R Z5274 u60 60) u124 124)⟩,⟨(R Z932 u81 81),(R u109 Z2116 109),Z3434,(R (R Z5637 u63 63) u127 127)⟩⟩,⟨⟨⟨Z182,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z182,Z182⟩,Z1330,(R u109 Z2356 109),Z4753⟩,⟨⟨(R u65 Z440 65),(R (R Z7413 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1490 93),(R u113 Z2613 113),(R (R Z5087 u63 63) u127 127)⟩,⟨⟨(R Z590 u16 16),Z7688,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1822,Z2982,(R (R Z5360 u60 60) u124 124)⟩,⟨(R Z988 u81 81),Z2183,Z3500,(R (R Z5716 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5851 u60 60) u63 63) u124 124) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1037 u88 88),Z2233,Z3639⟩,⟨⟨Z276,(R (R Z7113 u24 24) u88 88),Z276,Z276⟩,Z1370,Z2435,Z4836⟩,⟨⟨Z499,(R (R Z7455 u16 16) u80 80),Z499,Z499⟩,(R u93 Z1534 93),(R Z2731 u125 125),(R (R Z5156 u63 63) u127 127)⟩,⟨(R (R Z695 u13 13) u16 16),Z1868,(R u128 Z3195 128),(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6786 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1127,(R Z2265 u60 60),Z3763⟩,⟨⟨Z308,(R (R Z7235 u24 24) u88 88),Z308,Z308⟩,Z1424,(R u113 Z2515 113),(R (R Z4918 u60 60) u124 124)⟩,⟨⟨Z541,(R (R Z7568 u24 24) u88 88),Z541,Z541⟩,Z1606,Z2820,Z5222⟩,⟨(R Z776 u77 77),(R u39 Z1996 39),Z3335,(R (R Z5541 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z6826 u24 24) u88 88),Z141,Z141⟩,(R u29 Z1255 29),(R u109 Z2315 109),Z3873⟩,⟨⟨(R Z351 u103 103),(R (R Z7338 u24 24) u88 88),(R Z351 u103 103),(R Z351 u103 103)⟩,(R Z1463 u124 124),(R u113 Z2557 113),(R (R Z5039 u60 60) u124 124)⟩,⟨⟨Z561,(R (R Z7648 u24 24) u88 88),Z561,Z561⟩,(R u39 Z1770 39),(R u49 Z2895 49),(R (R Z5297 u63 63) u127 127)⟩,⟨Z941,Z2150,Z3455,(R (R (R (R Z5651 u60 60) u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨Z189,(R (R Z6972 u24 24) u88 88),Z189,Z189⟩,Z1337,(R u109 (R u102 Z2360 102) 109),Z4773⟩,⟨⟨(R Z455 u77 77),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 Z1502 29),(R u113 Z2617 113),Z5100⟩,⟨⟨Z595,Z7735,Z595,Z595⟩,Z1832,Z2992,(R (R Z5379 u60 60) u124 124)⟩,⟨Z993,Z2187,Z3536,(R (R Z5740 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5751 u60 60) u63 63) u124 124) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1004,Z2199,Z3582⟩,⟨⟨(R u1 Z195 1),(R (R Z7071 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1348,(R u109 Z2365 109),Z4794⟩,⟨⟨Z478,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z478,Z478⟩,(R u29 Z1507 29),Z2661,(R (R Z5124 u60 60) u124 124)⟩,⟨Z607,(R u104 Z1849 104),(R Z3023 u60 60),(R (R Z5415 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5870 u60 60) u63 63) u124 124) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1042,Z2239,Z3688⟩,⟨⟨Z284,(R (R Z7173 u16 16) u80 80),Z284,Z284⟩,Z1408,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z505,(R (R Z7476 u16 16) u80 80),Z505,Z505⟩,(R u29 Z1555 29),(R u102 Z2770 102),(R (R Z5182 u63 63) u127 127)⟩,⟨(R Z722 u77 77),(R u104 (R u102 Z1953 102) 104),(R u128 Z3306 128),(R (R Z5500 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6800,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1147 u88 88),Z2275,Z3816⟩,⟨⟨Z328,Z7280,Z328,Z328⟩,Z1440,(R u49 Z2528 49),(R (R Z4963 u60 60) u124 124)⟩,⟨⟨Z546,Z7582,Z546,Z546⟩,(R u128 Z1639 128),Z2841,(R (R Z5234 u63 63) u127 127)⟩,⟨Z920,(R u104 (R u102 Z2070 102) 104),Z3357,(R (R (R (R Z5585 u60 60) u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨Z165,Z6839,Z165,Z165⟩,(R u93 Z1293 93),Z2329,Z3878⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R u29 Z1474 29),(R u49 Z2589 49),(R (R (R (R Z5055 u60 60) u63 63) u124 124) u127 127)⟩,⟨⟨Z567,(R (R Z7655 u24 24) u88 88),Z567,Z567⟩,(R (R Z1813 u97 97) u103 103),(R Z2942 u125 125),(R (R Z5307 u60 60) u124 124)⟩,⟨Z969,Z2170,Z3465,(R (R Z5692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5780 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1018,Z2220,Z3614⟩,⟨⟨(R u65 Z233 65),(R (R Z7076 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1355,(R u45 Z2386 45),Z4811⟩,⟨⟨Z489,(R (R Z7435 u16 16) u80 80),Z489,Z489⟩,(R u93 Z1527 93),(R Z2675 u124 124),(R (R Z5135 u60 60) u124 124)⟩,⟨(R Z614 u80 80),(R u104 Z1855 104),(R (R Z3047 u124 124) u127 127),(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6767 u24 24) u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u93 Z1077 93),Z2247,Z3729⟩,⟨⟨(R u102 Z288 102),(R (R Z7193 u16 16) u80 80),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1413,(R u128 (R u104 Z2478 104) 128),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z512,Z7495,Z512,Z512⟩,(R u29 Z1567 29),(R u102 Z2776 102),(R (R (R (R Z5191 u60 60) u63 63) u124 124) u127 127)⟩,⟨(R (R Z748 u13 13) u16 16),(R u104 (R u102 Z1963 102) 104),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R (R (R Z5507 u60 60) u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6818 u24 24) u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1186,(R Z2293 u124 124),Z3830⟩,⟨⟨Z334,(R (R Z7300 u16 16) u80 80),Z334,Z334⟩,Z1447,(R u113 Z2550 113),(R (R Z4988 u60 60) u124 124)⟩,⟨⟨Z551,(R (R Z7636 u24 24) u88 88),Z551,Z551⟩,(R Z1736 u33 33),(R u104 Z2872 104),(R (R Z5257 u63 63) u127 127)⟩,⟨Z927,(R u45 Z2084 45),Z3399,(R (R Z5605 u60 60) u124 124)⟩⟩,⟨⟨⟨Z177,Z6850,Z177,Z177⟩,Z1323,(R u45 Z2335 45),Z4739⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z7404 u16 16) u80 80),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u93 Z1485 93),(R u113 Z2604 113),(R (R Z5070 u60 60) u124 124)⟩,⟨⟨Z575,(R (R Z7671 u24 24) u88 88),Z575,Z575⟩,Z1818,(R Z2972 u60 60),Z5316⟩,⟨(R Z984 u81 81),Z2179,Z3493,(R (R (R (R Z5706 u60 60) u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5847 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1029,Z2230,Z3619⟩,⟨⟨Z261,(R (R Z7108 u24 24) u88 88),Z261,Z261⟩,Z1359,(R u109 Z2412 109),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨Z496,(R (R Z7446 u16 16) u80 80),Z496,Z496⟩,(R u93 Z1531 93),(R Z2680 u124 124),(R (R Z5147 u63 63) u127 127)⟩,⟨Z671,(R u104 Z1861 104),(R (R Z3181 u61 61) u64 64),(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6782 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1116 u24 24),Z2255,Z3760⟩,⟨⟨(R u102 Z293 102),Z7208,(R u102 Z293 102),(R u102 Z293 102)⟩,Z1418,(R u113 Z2508 113),(R (R Z4901 u60 60) u124 124)⟩,⟨⟨Z524,(R (R Z7506 u24 24) u88 88),Z524,Z524⟩,(R u93 Z1590 93),Z2787,(R (R Z5207 u63 63) u127 127)⟩,⟨(R (R Z772 u77 77) u80 80),(R u102 Z1967 102),Z3323,Z5525⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6823 u24 24) u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1198 u88 88),(R u45 Z2302 45),Z3861⟩,⟨⟨(R Z348 u103 103),(R (R Z7332 u24 24) u88 88),(R Z348 u103 103),(R Z348 u103 103)⟩,Z1456,(R u113 Z2554 113),(R (R Z5009 u60 60) u124 124)⟩,⟨⟨Z557,(R (R Z7645 u24 24) u88 88),Z557,Z557⟩,(R u102 Z1756 102),(R u128 (R u104 Z2880 104) 128),(R (R Z5276 u63 63) u127 127)⟩,⟨(R Z933 u81 81),(R u109 Z2121 109),Z3451,(R (R Z5644 u60 60) u124 124)⟩⟩,⟨⟨⟨Z184,(R (R Z6941 u16 16) u80 80),Z184,Z184⟩,Z1332,(R u109 (R u102 Z2357 102) 109),(R (R Z4765 u60 60) u124 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z7414 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1493 93),(R u113 Z2614 113),Z5089⟩,⟨⟨(R Z591 u16 16),Z7691,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1826,Z2989,Z5368⟩,⟨Z989,Z2184,Z3503,(R (R Z5735 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5857 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1038 u88 88),Z2235,Z3644⟩,⟨⟨(R u102 Z277 102),(R (R Z7114 u24 24) u88 88),(R u102 Z277 102),(R u102 Z277 102)⟩,Z1380,(R (R Z2456 u40 40) u64 64),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨Z500,(R (R Z7459 u16 16) u80 80),Z500,Z500⟩,(R u93 Z1535 93),Z2734,(R (R Z5175 u60 60) u124 124)⟩,⟨(R (R Z718 u77 77) u80 80),Z1871,(R u128 Z3197 128),(R (R Z5470 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6787 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1142 u88 88),(R Z2266 u60 60),Z3764⟩,⟨⟨(R u39 Z309 39),Z7238,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1425,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4923⟩,⟨⟨Z542,(R (R Z7572 u24 24) u88 88),Z542,Z542⟩,(R (R Z1629 u16 16) u64 64),(R (R Z2834 u103 103) u127 127),Z5228⟩,⟨Z883,(R (R u39 Z2001 39) u40 40),Z3337,(R (R Z5548 u60 60) u124 124)⟩⟩,⟨⟨⟨Z158,(R (R Z6827 u24 24) u88 88),Z158,Z158⟩,(R u93 Z1281 93),(R u109 Z2318 109),Z3874⟩,⟨⟨(R Z352 u103 103),(R (R Z7341 u24 24) u88 88),(R Z352 u103 103),(R Z352 u103 103)⟩,(R Z1464 u124 124),(R u113 Z2558 113),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z562,(R (R Z7649 u24 24) u88 88),Z562,Z562⟩,(R Z1789 u33 33),(R u113 Z2921 113),(R (R Z5300 u60 60) u124 124)⟩,⟨(R Z959 u17 17),Z2151,Z3456,(R (R Z5652 u63 63) u127 127)⟩⟩,⟨⟨⟨Z190,(R (R Z6973 u24 24) u88 88),Z190,Z190⟩,Z1343,(R u109 Z2361 109),(R (R Z4781 u60 60) u124 124)⟩,⟨⟨Z459,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z459,Z459⟩,(R u29 Z1503 29),Z2626,(R (R Z5101 u63 63) u127 127)⟩,⟨⟨Z599,Z7748,Z599,Z599⟩,Z1833,(R Z2994 u124 124),(R (R Z5400 u60 60) u124 124)⟩,⟨Z997,Z2188,Z3542,(R (R Z5744 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5752 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1005,Z2209,Z3585⟩,⟨⟨(R u65 Z221 65),(R (R Z7072 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1349,Z2382,(R (R Z4796 u60 60) u124 124)⟩,⟨⟨Z483,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z483,Z483⟩,(R u29 Z1508 29),Z2664,(R (R Z5126 u63 63) u127 127)⟩,⟨Z611,(R u104 Z1850 104),Z3041,(R (R (R (R Z5416 u60 60) u63 63) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5872 u60 60) u63 63) u124 124) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u29 Z1044 29),Z2240,Z3708⟩,⟨⟨Z285,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z285,Z285⟩,Z1410,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z4865 u60 60) u124 124)⟩,⟨⟨Z506,(R (R Z7481 u16 16) u80 80),Z506,Z506⟩,(R u29 Z1556 29),Z2773,(R (R Z5187 u60 60) u124 124)⟩,⟨Z724,(R u104 (R u102 Z1954 102) 104),(R u128 Z3310 128),(R (R Z5503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6806 u24 24) u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,Z2277,Z3823⟩,⟨⟨Z329,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z329,Z329⟩,Z1442,(R u49 Z2529 49),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z547,Z7599,Z547,Z547⟩,(R u128 Z1645 128),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z5244 u60 60) u124 124)⟩,⟨Z921,(R u104 (R u102 Z2071 102) 104),Z3393,(R (R Z5595 u60 60) u124 124)⟩⟩,⟨⟨⟨Z172,Z6841,Z172,Z172⟩,(R Z1304 u81 81),(R u45 Z2330 45),Z3879⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z7400 u16 16) u80 80),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R u29 Z1477 29),(R u49 Z2590 49),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z568,(R (R Z7656 u24 24) u88 88),Z568,Z568⟩,(R (R Z1814 u97 97) u103 103),Z2946,(R (R Z5310 u60 60) u124 124)⟩,⟨Z979,Z2171,Z3467,(R (R Z5699 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5786 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,Z2222,Z3615⟩,⟨⟨(R Z244 u77 77),(R (R Z7078 u16 16) u80 80),(R Z244 u77 77),(R Z244 u77 77)⟩,Z1356,(R u45 Z2395 45),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z491,(R (R Z7437 u16 16) u80 80),Z491,Z491⟩,(R u93 Z1528 93),(R Z2676 u124 124),(R (R Z5137 u63 63) u127 127)⟩,⟨Z615,(R u104 Z1856 104),(R (R Z3048 u124 124) u127 127),Z5443⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6779 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1082 93),Z2249,Z3756⟩,⟨⟨(R u102 Z289 102),(R (R Z7195 u16 16) u80 80),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1414,(R u49 Z2492 49),(R (R Z4891 u60 60) u124 124)⟩,⟨⟨Z518,Z7497,Z518,Z518⟩,(R u93 Z1580 93),(R u102 Z2777 102),(R (R Z5192 u63 63) u127 127)⟩,⟨Z767,(R u104 (R u102 Z1964 102) 104),(R u128 (R Z3314 u127 127) 128),(R (R Z5508 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6819 u24 24) u88 88),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1195 u88 88),(R Z2294 u124 124),Z3848⟩,⟨⟨Z340,(R (R Z7301 u16 16) u80 80),Z340,Z340⟩,Z1450,(R u113 Z2551 113),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z554,(R (R Z7637 u24 24) u88 88),Z554,Z554⟩,(R (R Z1737 u33 33) u38 38),(R u128 (R u104 Z2874 104) 128),(R (R Z5265 u60 60) u124 124)⟩,⟨(R Z930 u81 81),(R u109 Z2110 109),Z3417,(R (R Z5607 u63 63) u127 127)⟩⟩,⟨⟨⟨Z178,Z6863,Z178,Z178⟩,Z1328,(R u45 Z2336 45),(R (R Z4748 u60 60) u124 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z7405 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1486 93),(R u113 Z2605 113),(R (R Z5072 u63 63) u127 127)⟩,⟨⟨Z581,(R (R Z7674 u24 24) u88 88),Z581,Z581⟩,Z1820,Z2978,(R (R Z5337 u60 60) u124 124)⟩,⟨(R Z985 u81 81),Z2180,Z3495,(R (R Z5707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5849 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1035,Z2231,Z3620⟩,⟨⟨Z264,(R (R Z7109 u24 24) u88 88),Z264,Z264⟩,Z1368,(R u109 Z2421 109),Z4833⟩,⟨⟨Z497,(R (R Z7447 u16 16) u80 80),Z497,Z497⟩,(R u93 Z1532 93),(R u49 Z2682 49),(R (R Z5154 u60 60) u124 124)⟩,⟨(R (R Z693 u13 13) u16 16),(R u104 Z1862 104),(R (R Z3182 u61 61) u64 64),Z5459⟩⟩,⟨⟨⟨Z87,(R (R Z6783 u16 16) u80 80),Z87,Z87⟩,(R Z1117 u24 24),Z2257,Z3761⟩,⟨⟨Z294,Z7209,Z294,Z294⟩,Z1419,(R u113 Z2511 113),(R (R (R (R Z4902 u60 60) u63 63) u124 124) u127 127)⟩,⟨⟨Z531,Z7516,Z531,Z531⟩,(R u93 Z1591 93),(R u39 Z2797 39),Z5211⟩,⟨(R (R Z773 u77 77) u80 80),(R u102 Z1969 102),Z3326,Z5530⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6824 u24 24) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1199 u88 88),(R u109 Z2313 109),Z3866⟩,⟨⟨(R Z349 u103 103),(R (R Z7333 u24 24) u88 88),(R Z349 u103 103),(R Z349 u103 103)⟩,(R Z1461 u124 124),(R u113 Z2555 113),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z558,(R (R Z7646 u24 24) u88 88),Z558,Z558⟩,(R Z1762 u97 97),(R u128 (R u104 Z2883 104) 128),(R (R Z5295 u60 60) u124 124)⟩,⟨(R Z934 u81 81),(R u109 Z2122 109),Z3452,(R (R Z5647 u60 60) u124 124)⟩⟩,⟨⟨⟨Z187,(R (R Z6947 u24 24) u88 88),Z187,Z187⟩,Z1335,(R u109 Z2358 109),Z4766⟩,⟨⟨(R u65 Z446 65),(R (R Z7416 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2615 113),Z5090⟩,⟨⟨Z593,Z7699,Z593,Z593⟩,Z1827,Z2990,(R (R Z5370 u60 60) u124 124)⟩,⟨Z991,Z2185,Z3528,Z5736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5861 u60 60) u63 63) u124 124) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1039,Z2236,Z3680⟩,⟨⟨Z281,Z7133,Z281,Z281⟩,Z1395,(R (R Z2457 u16 16) u40 40),(R (R Z4846 u60 60) u124 124)⟩,⟨⟨Z501,(R (R Z7468 u16 16) u80 80),Z501,Z501⟩,(R u93 Z1536 93),Z2749,Z5176⟩,⟨(R (R Z719 u77 77) u80 80),(R u109 (R u102 Z1905 102) 109),(R Z3209 u125 125),(R (R Z5491 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6793,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1143 u88 88),Z2269,Z3793⟩,⟨⟨(R u39 Z310 39),Z7239,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1427,(R u49 Z2524 49),(R (R Z4934 u60 60) u124 124)⟩,⟨⟨Z543,(R (R Z7573 u24 24) u88 88),Z543,Z543⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z2837 u103 103) u127 127),Z5230⟩,⟨Z894,(R u104 (R u102 Z2067 102) 104),Z3339,(R (R Z5569 u60 60) u124 124)⟩⟩,⟨⟨⟨Z159,Z6829,Z159,Z159⟩,(R u93 Z1286 93),(R u109 Z2319 109),Z3875⟩,⟨⟨Z353,Z7364,Z353,Z353⟩,(R u29 Z1468 29),(R u49 Z2576 49),(R (R Z5044 u60 60) u124 124)⟩,⟨⟨Z563,(R (R Z7650 u24 24) u88 88),Z563,Z563⟩,Z1799,(R u113 Z2927 113),(R (R Z5302 u63 63) u127 127)⟩,⟨(R Z960 u17 17),Z2152,Z3460,(R (R Z5660 u60 60) u124 124)⟩⟩,⟨⟨⟨Z191,(R (R Z6980 u24 24) u88 88),Z191,Z191⟩,Z1344,(R u109 Z2362 109),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z471,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z471,Z471⟩,(R u29 Z1504 29),Z2647,(R (R Z5112 u60 60) u124 124)⟩,⟨⟨Z601,Z7776,Z601,Z601⟩,Z1834,(R Z2995 u124 124),(R (R Z5402 u63 63) u127 127)⟩,⟨Z998,Z2189,Z3543,(R (R Z5746 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5771 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1009,Z2217,Z3589⟩,⟨⟨(R u65 Z227 65),(R (R Z7073 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1353,(R u45 Z2383 45),Z4808⟩,⟨⟨Z486,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z486,Z486⟩,(R u29 Z1509 29),Z2667,Z5127⟩,⟨(R Z612 u80 80),(R u104 Z1851 104),Z3045,(R (R Z5417 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6719 u24 24) u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1070 93),Z2242,Z3710⟩,⟨⟨(R u102 Z286 102),(R (R Z7191 u16 16) u80 80),(R u102 Z286 102),(R u102 Z286 102)⟩,Z1411,(R u128 (R u104 Z2469 104) 128),(R (R Z4886 u60 60) u124 124)⟩,⟨⟨Z509,(R (R Z7489 u24 24) u88 88),Z509,Z509⟩,(R u29 Z1564 29),(R u102 Z2774 102),(R (R Z5189 u63 63) u127 127)⟩,⟨(R (R Z746 u13 13) u16 16),(R u102 Z1956 102),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R (R Z5505 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6807,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1169 u24 24),Z2283,Z3827⟩,⟨⟨Z331,(R (R Z7296 u16 16) u80 80),Z331,Z331⟩,Z1444,(R u49 Z2532 49),Z4966⟩,⟨⟨Z548,(R (R Z7633 u24 24) u88 88),Z548,Z548⟩,(R (R Z1653 u80 80) u88 88),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z5246 u63 63) u127 127)⟩,⟨Z923,(R u104 (R u102 Z2072 102) 104),Z3395,(R (R Z5597 u63 63) u127 127)⟩⟩,⟨⟨⟨Z175,Z6842,Z175,Z175⟩,Z1307,(R u45 Z2332 45),Z3881⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z7401 u16 16) u80 80),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2602 113),Z5062⟩,⟨⟨Z569,(R (R Z7667 u24 24) u88 88),Z569,Z569⟩,(R Z1815 u97 97),Z2965,(R (R (R (R Z5311 u60 60) u63 63) u124 124) u127 127)⟩,⟨Z980,Z2175,Z3488,(R (R Z5702 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z5787 u60 60) u63 63) u124 124) u127 127),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1024,Z2225,Z3617⟩,⟨⟨Z247,(R (R Z7079 u16 16) u80 80),Z247,Z247⟩,Z1357,(R u45 (R u39 Z2397 39) 45),Z4821⟩,⟨⟨Z492,(R (R Z7438 u16 16) u80 80),Z492,Z492⟩,(R u93 Z1529 93),(R Z2678 u124 124),Z5141⟩,⟨(R Z616 u80 80),(R u104 Z1857 104),(R (R Z3050 u124 124) u127 127),(R (R Z5451 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6780 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1083 93),Z2251,Z3758⟩,⟨⟨(R u102 Z291 102),(R (R Z7196 u16 16) u80 80),(R u102 Z291 102),(R u102 Z291 102)⟩,Z1415,(R u113 Z2506 113),(R (R Z4898 u60 60) u124 124)⟩,⟨⟨Z519,(R (R Z7501 u24 24) u88 88),Z519,Z519⟩,(R u93 Z1581 93),(R u102 Z2780 102),Z5194⟩,⟨Z768,(R u104 (R u102 Z1965 102) 104),(R u128 (R (R Z3315 u124 124) u127 127) 128),Z5509⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6820 u24 24) u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1196 u88 88),(R u45 Z2297 45),Z3852⟩,⟨⟨Z343,(R (R Z7305 u16 16) u80 80),Z343,Z343⟩,Z1451,(R u113 Z2552 113),(R (R Z4999 u60 60) u124 124)⟩,⟨⟨Z555,(R (R Z7641 u24 24) u88 88),Z555,Z555⟩,(R u102 Z1749 102),(R u128 Z2877 128),(R (R Z5267 u63 63) u127 127)⟩,⟨(R Z931 u81 81),(R u109 Z2115 109),Z3418,(R (R Z5614 u60 60) u124 124)⟩⟩,⟨⟨⟨Z181,(R (R Z6920 u24 24) u88 88),Z181,Z181⟩,Z1329,(R u45 Z2339 45),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1489 93),(R u113 Z2612 113),(R (R Z5085 u60 60) u124 124)⟩,⟨⟨(R Z588 u16 16),(R (R Z7683 u24 24) u88 88),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1821,Z2979,(R (R Z5349 u60 60) u124 124)⟩,⟨(R Z986 u81 81),Z2182,Z3498,(R (R Z5714 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5850 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1036 u88 88),Z2232,Z3633⟩,⟨⟨Z275,(R (R Z7111 u24 24) u88 88),Z275,Z275⟩,Z1369,(R (R Z2433 u103 103) u127 127),(R (R Z4835 u60 60) u124 124)⟩,⟨⟨Z498,(R (R Z7454 u16 16) u80 80),Z498,Z498⟩,(R u93 Z1533 93),(R u113 Z2708 113),Z5155⟩,⟨(R (R Z694 u13 13) u16 16),(R u104 Z1863 104),(R Z3183 u61 61),(R (R Z5461 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z6784 u16 16) u80 80),Z88,Z88⟩,(R Z1119 u24 24),Z2260,Z3762⟩,⟨⟨Z300,(R (R Z7232 u24 24) u88 88),Z300,Z300⟩,Z1421,(R u113 Z2512 113),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨Z539,(R (R Z7567 u24 24) u88 88),Z539,Z539⟩,(R u93 Z1593 93),Z2817,(R (R Z5219 u60 60) u124 124)⟩,⟨(R (R Z774 u77 77) u80 80),(R u102 Z1975 102),Z3331,(R (R Z5539 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6825 u24 24) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1254,(R u109 Z2314 109),Z3868⟩,⟨⟨(R Z350 u103 103),(R (R Z7336 u24 24) u88 88),(R Z350 u103 103),(R Z350 u103 103)⟩,(R Z1462 u124 124),(R u113 Z2556 113),(R (R Z5018 u60 60) u124 124)⟩,⟨⟨Z559,(R (R Z7647 u24 24) u88 88),Z559,Z559⟩,Z1765,Z2893,Z5296⟩,⟨Z936,Z2136,Z3454,(R (R Z5649 u63 63) u127 127)⟩⟩,⟨⟨⟨Z188,(R (R Z6959 u24 24) u88 88),Z188,Z188⟩,Z1336,(R u109 Z2359 109),(R (R Z4767 u63 63) u127 127)⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1501 29),(R u113 Z2616 113),(R (R Z5099 u60 60) u124 124)⟩,⟨⟨Z594,Z7734,Z594,Z594⟩,Z1828,Z2991,Z5377⟩,⟨Z992,Z2186,Z3531,(R (R Z5737 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5867 u60 60) u63 63) u124 124) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1040 u88 88),Z2237,Z3682⟩,⟨⟨(R u102 Z282 102),Z7154,(R u102 Z282 102),(R u102 Z282 102)⟩,Z1400,(R (R Z2458 u16 16) u64 64),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨Z502,(R (R Z7469 u16 16) u80 80),Z502,Z502⟩,Z1553,(R Z2755 u38 38),(R (R Z5177 u63 63) u127 127)⟩,⟨(R (R Z720 u77 77) u80 80),(R u109 (R u102 Z1906 102) 109),(R u128 Z3304 128),(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6794 u24 24) u88 88),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1144 u88 88),Z2270,Z3794⟩,⟨⟨Z314,Z7241,Z314,Z314⟩,Z1430,(R u49 Z2525 49),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z544,(R (R Z7574 u24 24) u88 88),Z544,Z544⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z5232 u60 60) u124 124)⟩,⟨(R Z906 u17 17),(R u104 (R u102 Z2068 102) 104),Z3351,(R (R Z5571 u63 63) u127 127)⟩⟩,⟨⟨⟨Z160,Z6830,Z160,Z160⟩,(R u93 Z1287 93),(R u109 Z2322 109),Z3876⟩,⟨⟨Z354,Z7377,Z354,Z354⟩,(R u29 Z1470 29),(R u49 Z2579 49),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z564,(R (R Z7653 u24 24) u88 88),Z564,Z564⟩,Z1800,(R u113 Z2928 113),(R (R Z5304 u60 60) u124 124)⟩,⟨Z967,Z2159,Z3462,(R (R Z5669 u60 60) u124 124)⟩⟩,⟨⟨⟨Z192,(R (R Z7038 u16 16) u80 80),Z192,Z192⟩,Z1345,(R u109 (R u102 Z2363 102) 109),Z4784⟩,⟨⟨Z472,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z472,Z472⟩,(R u29 Z1505 29),(R Z2652 u60 60),Z5113⟩,⟨⟨Z605,Z7785,Z605,Z605⟩,Z1838,(R Z2996 u124 124),(R (R Z5405 u60 60) u124 124)⟩,⟨Z999,Z2197,Z3564,(R (R Z5749 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16403 ok16403)
