import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26857 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6641530507245635469328) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 9298113881832055013440) (lf 125355869642884) (lf 125355869642884)) (node (lf 141300197744825) (lf 747672308155727880) (lf 141300197744825) (lf 141300197744825)) (lf 1135039063399366828)) (node (node (lf 13624270987) (lf 9297933715856727310360) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 1130522263121756172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762089264516544363790356) (lf 6789077440436839301140) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9298262528114529304756)) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 17181139072) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810635) (lf 15838576688) (lf 1810635) (lf 1810635)) (lf 3514795)) (node (node (lf 1253401) (lf 8855401020266358947884) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 1130538759554515012) (lf 516139) (lf 516139)) (node (lf 7047258181) (lf 1107976775717486630) (lf 7047258181) (lf 7047258181)) (lf 3490125))) (node (node (node (lf 9463472261) (lf 7084324422609508073488) (lf 9463472261) (lf 9463472261)) (node (lf 3825606695) (lf 123159530176596) (lf 3825606695) (lf 3825606695)) (node (lf 179226167271430) (lf 9445705818034183798792) (lf 179226167271430) (lf 179226167271430)) (lf 70926084202605)) (node (node (lf 95118293082253) (lf 6346391615862070296604) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780147877691534) (lf 16845537300) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 101165136543766) (lf 1761367) (lf 1761367)) (lf 2056427)) (node (node (lf 86321931657349) (lf 98966650126366) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 1130504672680280102) (lf 1499191) (lf 1499191)) (node (lf 761941) (lf 130855172161606) (lf 761941) (lf 761941)) (lf 3375389)) (node (node (lf 101715094462613) (lf 105564793733166) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 1130533264412213352) (lf 2056363) (lf 2056363)) (node (lf 7449944167) (lf 1153022668266995760) (lf 7449944167) (lf 7449944167)) (lf 3490145))) (node (node (node (lf 1543626759) (lf 98965710602256) (lf 1543626759) (lf 1543626759)) (node (lf 10920724719606016802824) (lf 10402988040) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 15637979273) (lf 738667307924226060) (lf 15637979273) (lf 15637979273)) (lf 17248952559)) (node (node (lf 87420906365063) (lf 94568469331996) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477613) (lf 1130494776001740822) (lf 4362477613) (lf 4362477613)) (node (lf 9076798002144061472918) (lf 7969822184643240591382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1720439936224313406)) (node (node (lf 17044108140563) (lf 9298113863140357341214) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968418983) (lf 138001057775664) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 747687701318516772) (lf 778327) (lf 778327)) (lf 3440941)) (node (node (lf 1286299) (lf 105565196386356) (lf 1286299) (lf 1286299)) (node (lf 16980123837) (lf 639585917098639368) (lf 16980123837) (lf 16980123837)) (node (lf 16577781927) (lf 8560181064089500958776) (lf 16577781927) (lf 16577781927)) (lf 3309941))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 1130531058946473992) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843345) (lf 129751902421006) (lf 1843345) (lf 1843345)) (lf 68727329300533)) (node (node (lf 1224988445433233416) (lf 7896026204447548293148) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16308953267) (lf 16845684774) (lf 16308953267) (lf 16308953267)) (node (lf 123709622509721) (lf 134151425392676) (lf 123709622509721) (lf 123709622509721)) (lf 141304157569248)) (node (node (lf 100615582834823) (lf 8855256905078282829868) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543157) (lf 882806692436803640) (lf 4362543157) (lf 4362543157)) (node (lf 17248821469) (lf 7305793448880598712356) (lf 17248821469) (lf 17248821469)) (lf 3473729)) (node (node (lf 10551960982613777399830) (lf 1490998) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516143) (lf 101164197019656) (lf 516143) (lf 516143)) (node (lf 8389501035) (lf 9076897081329353392216) (lf 8389501035) (lf 8389501035)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 7822122127965194256400) (lf 1204357) (lf 1204357)) (node (lf 3691372583) (lf 131954281152576) (lf 3691372583) (lf 3691372583)) (node (lf 1153027620231151800) (lf 9002758780282980319240) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449960495)) (node (node (lf 24740957888523) (lf 98966247473176) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941189316623) (lf 10403037198) (lf 26941189316623) (lf 26941189316623)) (node (lf 117112149942421) (lf 108861583835156) (lf 117112149942421) (lf 117112149942421)) (lf 7986896951)) (node (node (lf 46731190542357) (lf 138548935098396) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 828752501791981604) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827019) (lf 17180917808) (lf 1827019) (lf 1827019)) (lf 3162383)) (node (node (lf 31337759301641) (lf 7896017207143898185774) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 1130533262130511942) (lf 1548467) (lf 1548467)) (node (lf 15906709733) (lf 8560181054193896308774) (lf 15906709733) (lf 15906709733)) (lf 3490135))) (node (node (node (lf 10000375941) (lf 8855211853688846254096) (lf 10000375941) (lf 10000375941)) (node (lf 7046897703) (lf 123159664394326) (lf 7046897703) (lf 7046897703)) (node (lf 14430036103) (lf 9076870015751124008968) (lf 14430036103) (lf 14430036103)) (lf 70926084202545)) (node (node (lf 774698310208405636) (lf 7822131141761518780444) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664227982) (lf 1130511268542185492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 130851950936086) (lf 47834326425623) (lf 47834326425623)) (lf 14020102025498287898684)) (node (node (lf 117108257235077) (lf 7896026205547059920926) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633258007) (lf 1130512369261789222) (lf 65424633258007) (lf 65424633258007)) (node (lf 761885) (lf 129756868477016) (lf 761885) (lf 761885)) (lf 3490077)) (node (node (lf 101715094446217) (lf 1425454) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575917) (lf 1108013062084804712) (lf 4362575917) (lf 4362575917)) (node (lf 7986864231) (lf 1062977062656868400) (lf 7986864231) (lf 7986864231)) (lf 3195235))) (node (node (node (lf 4765048839) (lf 8855256889685120040976) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783114616842) (lf 1130494775062216712) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1044953874094915720) (lf 828739301008605196) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 17248952553)) (node (node (lf 96217938911367) (lf 95667980976156) (lf 96217938911367) (lf 96217938911367)) (node (lf 62126769446957) (lf 882790749182656534) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106603545) (lf 8560262110191096102934) (lf 48934106603545) (lf 48934106603545)) (lf 8658067521)) (node (node (lf 47832447000599) (lf 9298239963929923944478) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 118757658394672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321375) (lf 8560036937906308562980) (lf 15101321375) (lf 15101321375)) (lf 3391797)) (node (node (lf 1286173) (lf 1474612) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 5534689829625983565832) (lf 12684992669) (lf 12684992669)) (node (lf 1621357445551800420) (lf 8707908139066776682552) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3449251))) (node (node (node (lf 9731907719) (lf 9298239956233342550032) (lf 9731907719) (lf 9731907719)) (node (lf 90673421238059478307651596) (lf 1130537656016338952) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 140747018862606) (lf 14430150867) (lf 14430150867)) (lf 13724936101522781667380)) (node (node (lf 79724190736521) (lf 7822284264148849655836) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 16845832248) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564368537) (lf 101166210285606) (lf 14564368537) (lf 14564368537)) (lf 141303352131776)) (node (node (lf 118208171532435) (lf 7822284272944942678060) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 1044936279022436408) (lf 106115288719541) (lf 106115288719541)) (node (lf 942183) (lf 9076689887159191650340) (lf 942183) (lf 942183)) (lf 3178821)) (node (node (lf 999903581552459926) (lf 117659958689846) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 129751499767816) (lf 12953575583) (lf 12953575583)) (node (lf 8389501029) (lf 9445804950002544263272) (lf 8389501029) (lf 8389501029)) (lf 3539327)))) (node (node (node (node (lf 80273610948740) (lf 6346391609265000529936) (lf 80273610948740) (lf 80273610948740)) (node (lf 126456052433063) (lf 138552693194836) (lf 126456052433063) (lf 126456052433063)) (node (lf 1613893) (lf 1044909887320358920) (lf 1613893) (lf 1613893)) (lf 132507192058031)) (node (node (lf 24740957888517) (lf 105563317338136) (lf 24740957888517) (lf 24740957888517)) (node (lf 91276186993368266130636814) (lf 85221681004558) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510330671253) (lf 828743699055116308) (lf 121510330671253) (lf 121510330671253)) (lf 135805995245751)) (node (node (lf 46732801122309) (lf 94568603549726) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702859460757) (lf 1044925283906158628) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728667) (lf 134152767569976) (lf 1728667) (lf 1728667)) (lf 3490065)) (node (node (lf 48929945329673) (lf 7896026214343152943150) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 1044953871208480856) (lf 1564851) (lf 1564851)) (node (lf 16443613413) (lf 9076870032243798425638) (lf 16443613413) (lf 16443613413)) (lf 3342681))) (node (node (node (lf 13221666949) (lf 7084333429808762830864) (lf 13221666949) (lf 13221666949)) (node (lf 7046832165) (lf 131956428636256) (lf 7046832165) (lf 7046832165)) (node (lf 1777863) (lf 90169349013516) (lf 1777863) (lf 1777863)) (lf 70926084153393)) (node (node (lf 1171471) (lf 9297870667660967264284) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 1130531059751780372) (lf 26941189365777) (lf 26941189365777)) (node (lf 118211661586583) (lf 7969732112650693017622) (lf 118211661586583) (lf 118211661586583)) (lf 141304224653501)) (node (node (lf 117110136348821) (lf 8855301933377975222302) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 1130531060959739942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 130857453863016) (lf 15101304989) (lf 15101304989)) (lf 3440927)) (node (node (lf 828746454143238280) (lf 8855401021365870575662) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 1153059509154873452) (lf 4094074909) (lf 4094074909)) (node (lf 16040927463) (lf 1153051255569743920) (lf 16040927463) (lf 16040927463)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 8855301925681393827856) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 1130504670667014152) (lf 11745452171) (lf 11745452171)) (node (lf 7315480645) (lf 1152998479011119116) (lf 7315480645) (lf 7315480645)) (lf 16577896691)) (node (node (lf 783713206245908618) (lf 6715425576528734748700) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7583703057) (lf 1130531059885998102) (lf 7583703057) (lf 7583703057)) (node (lf 12691792317210438565912) (lf 9076897045045469675542) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 70926889525345)) (node (node (lf 84023517546404981246148614) (lf 95669054717996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 138004547862576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695256) (lf 972867685371478052) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3424567)) (node (node (lf 85837127663780156267462668) (lf 123157382692916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 9445399573259522048008) (lf 4362592311) (lf 4362592311)) (node (lf 7449960523) (lf 8560181070686570725444) (lf 7449960523) (lf 7449960523)) (lf 3391869))) (node (node (node (lf 10268844169) (lf 7895909108658213191704) (lf 10268844169) (lf 10268844169)) (node (lf 130303739125901) (lf 1153059502443986952) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 8560027918612425900046) (lf 14430134419) (lf 14430134419)) (lf 139104664576181)) (node (node (lf 79724123619464) (lf 9298023790048298139676) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987297813) (lf 16846094424) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 130853024677926) (lf 761931) (lf 761931)) (lf 3219847)) (node (node (lf 118209782210711) (lf 9298023798844391161900) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992472) (lf 1130538758749208632) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990885) (lf 9076870031144286797860) (lf 1990885) (lf 1990885)) (lf 3162439)) (node (node (lf 3557138469) (lf 138550679928886) (lf 3557138469) (lf 3557138469)) (node (lf 864796144030826654) (lf 140746616209416) (lf 864796144030826654) (lf 864796144030826654)) (lf 139104127639725) (lf 7084234350616960499728)))) (node (node (node (node (lf 1409392645) (lf 86871082516496) (lf 1409392645) (lf 1409392645)) (node (lf 3288653861) (lf 1966192) (lf 3288653861) (lf 3288653861)) (node (lf 1459221260487139332) (lf 1152996279987863560) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 131957436235950)) (node (node (lf 95117487743115) (lf 116558433779736) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971431) (lf 1071941932995690510) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406036) (lf 9445561709443177447444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 135805928128694)) (node (node (lf 117108257235091) (lf 6715398556030482104350) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 1153059504323035172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321749) (lf 118760409858116) (lf 6510321749) (lf 6510321749)) (lf 3293461)) (node (node (lf 10330573028832560988180) (lf 105564793733166) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 1130537661385048152) (lf 1466539) (lf 1466539)) (node (lf 16443547813) (lf 972878680487821360) (lf 16443547813) (lf 16443547813)) (lf 3375457))) (node (node (node (lf 1006706695) (lf 9297942718657935556624) (lf 1006706695) (lf 1006706695)) (node (lf 3825606665) (lf 698139315229851656) (lf 3825606665) (lf 3825606665)) (node (lf 1777861) (lf 134149814779916) (lf 1777861) (lf 1777861)) (lf 141303419363565)) (node (node (lf 25840603750411) (lf 94568469331996) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583703087) (lf 10403102742) (lf 7583703087) (lf 7583703087)) (node (lf 9076798002144061571270) (lf 828744798566744086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9335178535360133824700)) (node (node (lf 7822230218758660702340) (lf 131951999451166) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091735) (lf 1107976778201088038) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 140753327095916) (lf 1826911) (lf 1826911)) (lf 3457321)) (node (node (lf 972878684850667656) (lf 9298239972726016966702) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389107741) (lf 630578717843881992) (lf 8389107741) (lf 8389107741)) (node (lf 16577847527) (lf 1153055653616320560) (lf 16577847527) (lf 16577847527)) (lf 3375473))) (node (node (node (lf 11208417415) (lf 1179664) (lf 11208417415) (lf 11208417415)) (node (lf 24741897609229) (lf 1130512367248523272) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495254454881517580) (lf 9076473702282449567758) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 16577880243)) (node (node (lf 9346855575561) (lf 98966515908636) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 1130538756467507222) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509781) (lf 108862657576996) (lf 123709622509781) (lf 123709622509781)) (lf 141304224686305)) (node (node (lf 118207768879251) (lf 98967589650476) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 135250333057072) (lf 3825655861) (lf 3825655861)) (node (lf 1585337444088922200) (lf 7305739405685070168100) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3522875)) (node (node (lf 990878240020267148) (lf 105565330604086) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309039) (lf 9445408580458776805384) (lf 4228309039) (lf 4228309039)) (node (lf 16040943819) (lf 9076843028238220197958) (lf 16040943819) (lf 16040943819)) (lf 3506557))) (node (node (node (lf 9597722763) (lf 7084324427007554584600) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 747682759690207244) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 8560117990604973473806) (lf 48933972254741) (lf 48933972254741)) (lf 1135041812513980628)) (node (node (lf 14161191059) (lf 138548935098396) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 16846258284) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 614427) (lf 13153894448) (lf 614427) (lf 614427)) (lf 3318163)) (node (node (lf 7896026205551489900690) (lf 1409068) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105565532897432) (lf 1044942876092203076) (lf 105565532897432) (lf 105565532897432)) (node (lf 133056612319460) (lf 1044926379994775590) (lf 133056612319460) (lf 133056612319460)) (lf 3293511)) (node (node (lf 99517413499013) (lf 131954281152576) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664705601592) (lf 7969732104954111623176) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 139104127590573) (lf 9297843639466133225488))))) (node (node (node (node (node (lf 1161938600137375748) (lf 6715317483540607893520) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125356406513796) (lf 8855401031261475225664) (lf 125356406513796) (lf 125356406513796)) (node (lf 141300197728441) (lf 6789149491433807593480) (lf 141300197728441) (lf 141300197728441)) (lf 1957999)) (node (node (lf 13624500363) (lf 7822203197156533583896) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763625100) (lf 1044920335097200652) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632852) (lf 7969669061156398088212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041811574325428)) (node (node (lf 1220629) (lf 9298122869240100470812) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 17181925504) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056413) (lf 15972810800) (lf 2056413) (lf 2056413)) (lf 3547567)) (node (node (lf 13745439023113) (lf 117659287601196) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 1153059506470518852) (lf 417835) (lf 417835)) (node (lf 7852630117) (lf 1153012772662280230) (lf 7852630117) (lf 7852630117)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 94567664025616) (lf 10000343173) (lf 10000343173)) (node (lf 3288653833) (lf 131955623329876) (lf 3288653833) (lf 3288653833)) (node (lf 179227241013254) (lf 9445777875628221857800) (lf 179227241013254) (lf 179227241013254)) (lf 62129856946225)) (node (node (lf 95118293049477) (lf 6715326497336932417564) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 738675560972320788) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 108861718052886) (lf 65426915254343) (lf 65426915254343)) (lf 2072701)) (node (node (lf 99516339658901) (lf 98966650126366) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 882796796832153638) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369941) (lf 135253218738246) (lf 8389369941) (lf 8389369941)) (lf 3391773)) (node (node (lf 119307280507029) (lf 116559910174766) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056347) (lf 1071984265065775208) (lf 2056347) (lf 2056347)) (node (lf 7986815079) (lf 972886377069330480) (lf 7986815079) (lf 7986815079)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 9297969740255699828752) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 16845438984) (lf 1400875) (lf 1400875)) (node (lf 1908953) (lf 8560027917512914272268) (lf 1908953) (lf 1908953)) (lf 141303419347177)) (node (node (lf 96216999387271) (lf 9297933718055750565916) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288702993) (lf 85222217875478) (lf 3288702993) (lf 3288702993)) (node (lf 9076798001593970114710) (lf 9076626829067826954262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105473)) (node (node (lf 17044108140551) (lf 8855401012569777553438) (lf 17044108140551) (lf 17044108140551)) (node (lf 135801968418967) (lf 138001863180336) (lf 135801968418967) (lf 135801968418967)) (node (lf 6376054815) (lf 6789149506826970382372) (lf 6376054815) (lf 6376054815)) (lf 3457325)) (node (node (lf 1302683) (lf 7896071253637961613364) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 6789041405042750504968) (lf 12685058221) (lf 12685058221)) (node (lf 15503777959) (lf 9076689898154307928120) (lf 15503777959) (lf 15503777959)) (lf 3211639))) (node (node (node (lf 1677860873) (lf 8855446040869469945872) (lf 1677860873) (lf 1677860873)) (node (lf 90671650296583557193433100) (lf 1130533257969762312) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1974417) (lf 130851414065166) (lf 1974417) (lf 1974417)) (lf 68727329169461)) (node (node (lf 1225005488064806924) (lf 100066027552796) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1089971177462849682) (lf 1269808) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14564384921) (lf 135250937036836) (lf 14564384921) (lf 14564384921)) (lf 141304157569216)) (node (node (lf 118207768879239) (lf 100067101294636) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 1130511270958104632) (lf 35737953542169) (lf 35737953542169)) (node (lf 17248821465) (lf 7969885242734605287460) (lf 17248821465) (lf 17248821465)) (lf 3506497)) (node (node (lf 10551960982613777399822) (lf 138550679928886) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516127) (lf 108860778528776) (lf 516127) (lf 516127)) (node (lf 8389533805) (lf 9445840970003470270552) (lf 8389533805) (lf 8389533805)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 8855139796094808195088) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 138551351017536) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441922748) (lf 9076545756577952743432) (lf 140750441922748) (lf 140750441922748)) (lf 7449927727)) (node (node (lf 24740957921293) (lf 7084369463003828371480) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060967) (lf 16845488142) (lf 61026184060967) (lf 61026184060967)) (node (lf 134705007239381) (lf 118757188632596) (lf 134705007239381) (lf 134705007239381)) (lf 7986798679)) (node (node (lf 46732801155093) (lf 6420241643651337650206) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 882795697320525860) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056415) (lf 108863999754296) (lf 2056415) (lf 2056415)) (lf 3244303)) (node (node (lf 48929945346057) (lf 98967723868206) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548459) (lf 1130534361642156102) (lf 1548459) (lf 1548459)) (node (lf 16443580645) (lf 9076689888258703278118) (lf 16443580645) (lf 16443580645)) (lf 3178841))) (node (node (node (lf 11074117765) (lf 94567664025616) (lf 11074117765) (lf 11074117765)) (node (lf 7046750217) (lf 131955757547606) (lf 7046750217) (lf 7046750217)) (node (lf 126458200121478) (lf 78074720927756) (lf 126458200121478) (lf 126458200121478)) (lf 70926084186217)) (node (node (lf 774704907479523466) (lf 7895918118056491204636) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8781505959233624260750) (lf 1130512368053829652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003799) (lf 135249997512726) (lf 65426781003799) (lf 65426781003799)) (lf 14020088509751603462204)) (node (node (lf 117110136316053) (lf 8855256897381701435422) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 972868789379727398) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369885) (lf 130856380121176) (lf 8389369885) (lf 8389369885)) (lf 3522845)) (node (node (lf 119307280490633) (lf 138550143057966) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575901) (lf 1153059508886437992) (lf 4362575901) (lf 4362575901)) (node (lf 7449927751) (lf 1071984262045827120) (lf 7449927751) (lf 7449927751)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 100065222246416) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 85221278351368) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1044912086343614476) (lf 1663051) (lf 1663051)) (lf 1153054011731837160)) (node (node (lf 6420178585566483398790) (lf 7895990175650529263644) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695672337) (lf 1130511268676403222) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348761) (lf 9076770944255903072278) (lf 53332287348761) (lf 53332287348761)) (lf 8657969249)) (node (node (lf 30238650327059) (lf 138549069316126) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 138003205521456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038111) (lf 9002758795676143108132) (lf 14967038111) (lf 14967038111)) (lf 3424565)) (node (node (lf 10478164980977407000588) (lf 116560312827956) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091053) (lf 81372987424776) (lf 16980091053) (lf 16980091053)) (node (lf 16175145191) (lf 9445777902016500924472) (lf 16175145191) (lf 16175145191)) (lf 3187075))) (node (node (node (lf 10268778631) (lf 138548129792016) (lf 10268778631) (lf 10268778631)) (node (lf 90673421238057828838834188) (lf 1107970729612066824) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309199059) (lf 6125057700878335901710) (lf 16309199059) (lf 16309199059)) (lf 13724904574675183108148)) (node (node (lf 9731956877) (lf 7896071240443822080028) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412517) (lf 13154607172) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272217) (lf 108862791794726) (lf 15101272217) (lf 15101272217)) (lf 1157563658807279808)) (node (node (lf 118209782145171) (lf 7896071249239915102252) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 1130531062167699512) (lf 101717107974297) (lf 101717107974297)) (node (lf 1594336947366314084) (lf 9076770951952484466724) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3195205)) (node (node (lf 999903581552459918) (lf 123157516910646) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 130851011411976) (lf 12819292335) (lf 12819292335)) (node (lf 8389500973) (lf 9445804952201567518828) (lf 8389500973) (lf 8389500973)) (lf 5756068777307456864272)))) (node (node (node (node (lf 872488965) (lf 6420178585559972954128) (lf 872488965) (lf 872488965)) (node (lf 126455515504774) (lf 131955757547606) (lf 126455515504774) (lf 126455515504774)) (node (lf 6778691653) (lf 1062924286098276360) (lf 6778691653) (lf 6778691653)) (lf 131957436268774)) (node (node (lf 1946263557) (lf 9298023787849274884120) (lf 1946263557) (lf 1946263557)) (node (lf 91277957880799342247591950) (lf 1130522263255973902) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 134704470204565) (lf 891794094777827348) (lf 134704470204565) (lf 134704470204565)) (lf 135805189939383)) (node (node (lf 83418980840614172431630340) (lf 8855211861385427648542) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 1071946881670430756) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 135252279214136) (lf 1663131) (lf 1663131)) (lf 3522833)) (node (node (lf 48932092846101) (lf 8855256906177794457646) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 1130531064315183192) (lf 1564843) (lf 1564843)) (node (lf 15906676933) (lf 9076897053841562697766) (lf 15906676933) (lf 15906676933)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 95667175669776) (lf 13221798021) (lf 13221798021)) (node (lf 3825508361) (lf 138553498501216) (lf 3825508361) (lf 3825508361)) (node (lf 1908935) (lf 9395634188) (lf 1908935) (lf 1908935)) (lf 13577380161132323242032)) (node (node (lf 17043571204107) (lf 6420241642551826022428) (lf 17043571204107) (lf 17043571204107)) (node (lf 62125695688749) (lf 1130533258775068692) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804116164759) (lf 9076536757075279380502) (lf 135804116164759) (lf 135804116164759)) (lf 9445872513900345131196)) (node (node (lf 6641530511650192507012) (lf 105563719991326) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957927) (lf 1071947981182058534) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353237) (lf 135255500439656) (lf 16980353237) (lf 16980353237)) (lf 3473695)) (node (node (lf 972861642219094152) (lf 117659421818926) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107765) (lf 1153055653616320539) (lf 8389107765) (lf 8389107765)) (node (lf 16577798375) (lf 1099009158747635760) (lf 16577798375) (lf 16577798375)) (lf 3309929))) (node (node (node (lf 10134610055) (lf 105562780467216) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 882790748243132424) (lf 15772016811) (lf 15772016811)) (node (lf 5033730061) (lf 8707691942095406694412) (lf 5033730061) (lf 5033730061)) (lf 16443662547)) (node (node (lf 783713206245908614) (lf 98966515908636) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 62126769446929) (lf 1130533258909286422) (lf 62126769446929) (lf 62126769446929)) (node (lf 1549287205854937112) (lf 91270471270436) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 70926889525313)) (node (node (lf 84023517546408279781031942) (lf 98967589650476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 130852286480432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348696) (lf 1044925280483147812) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359035)) (node (node (lf 103914386137229) (lf 131953475846196) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 82472499068936) (lf 4362592303) (lf 4362592303)) (node (lf 16040960235) (lf 9002902928456405270596) (lf 16040960235) (lf 16040960235)) (lf 3416479))) (node (node (node (lf 684626317392527492) (lf 85772107743256) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915460010125) (lf 10403020812) (lf 103915460010125) (lf 103915460010125)) (node (lf 1089988771796639890) (lf 747675606690611214) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 139104664461525)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 15570526312) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778323) (lf 135251071254566) (lf 778323) (lf 778323)) (lf 3227907)) (node (node (lf 118209782145159) (lf 116559775957036) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897460) (lf 1153059505665212472) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925351) (lf 9076897052742051069988) (lf 1925351) (lf 1925351)) (lf 3211591)) (node (node (lf 29140078338053) (lf 116561118134336) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581121) (lf 6125057697579801018376) (lf 1581121) (lf 1581121)) (lf 139104396091621) (lf 83572547584016)))) (node (node (node (node (lf 4630618117) (lf 6420241635954756255760) (lf 4630618117) (lf 4630618117)) (node (lf 3825524773) (lf 2064508) (lf 3825524773) (lf 3825524773)) (node (lf 14295801989) (lf 7969822176946659196936) (lf 14295801989) (lf 14295801989)) (lf 131407344877742)) (node (node (lf 95118293049483) (lf 117657945423896) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015105872015) (lf 1130534357884059662) (lf 105015105872015) (lf 105015105872015)) (node (lf 9002984002601856041108) (lf 9445705824631253565460) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 135805122822326)) (node (node (lf 99516339626131) (lf 95668115193886) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 91269867372582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794717) (lf 135253084520516) (lf 794717) (lf 794717)) (lf 3277079)) (node (node (lf 10330573028832560988168) (lf 7822284274044454305838) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466523) (lf 1130538760896692312) (lf 1466523) (lf 1466523)) (node (lf 15369543845) (lf 1044936275599491120) (lf 15369543845) (lf 15369543845)) (lf 3408225))) (node (node (node (lf 1543577607) (lf 7084360451406527102992) (lf 1543577607) (lf 1543577607)) (node (lf 7046897713) (lf 1130484879457419272) (lf 7046897713) (lf 7046897713)) (node (lf 1908933) (lf 135249326424076) (lf 1908933) (lf 1908933)) (lf 16175194349)) (node (node (lf 9961448974183116652550) (lf 7822194192156302082076) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737416622097) (lf 16845553686) (lf 35737416622097) (lf 35737416622097)) (node (lf 8191327264458147414166) (lf 972859988790083606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8658018415)) (node (node (lf 7822230220957683957892) (lf 1294366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 1130538757541249062) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 135255903092846) (lf 6510338135) (lf 6510338135)) (lf 3195179)) (node (node (lf 972878684850651272) (lf 138550143057966) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559221) (lf 78074452492296) (lf 12953559221) (lf 12953559221)) (node (lf 16040911047) (lf 1153056753127964720) (lf 16040911047) (lf 16040911047)) (lf 3408241))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 972862740790706184) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495254456089526284) (lf 91268994875406) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 16309182643)) (node (node (lf 26939175854093) (lf 7084369465202851627036) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148170899) (lf 11007123492) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 118758262374436) (lf 14564384981) (lf 14564384981)) (lf 141304224686273)) (node (node (lf 87421443301511) (lf 9297969755648862617644) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 138005219033136) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585337444088905816) (lf 8560118002699601379364) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3350935)) (node (node (lf 990895282651873428) (lf 105565330604086) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309023) (lf 90169080578056) (lf 4228309023) (lf 4228309023)) (node (lf 15772246187) (lf 9076897071433748742214) (lf 15772246187) (lf 15772246187)) (lf 3539325))) (node (node (node (lf 11476770955) (lf 94568200896536) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674276) (lf 1130494775330652172) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610133) (lf 8781478919489890746382) (lf 64327403610133) (lf 64327403610133)) (lf 1135041812513980596)) (node (node (lf 12013723795) (lf 116558702215196) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 16375832692) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12765570287955020955674) (lf 13288128560) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3326211)) (node (node (lf 7896026202252887867526) (lf 138550008840236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532881048) (lf 1130531062973005892) (lf 105565532881048) (lf 105565532881048)) (node (lf 1876069) (lf 1062940778772693030) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 125906229502117) (lf 1572928) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705601584) (lf 8560027915313891016712) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1135039063399416036) (lf 5829873768000938803216))))) (node (node (node (node (node (lf 1106053) (lf 7084252365015470014480) (lf 1106053) (lf 1106053)) (node (lf 1026919682631049348) (lf 117660629778496) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 106115624304824) (lf 7969741112153366380552) (lf 106115624304824) (lf 106115624304824)) (lf 7584211051)) (node (node (lf 7453250302387237781643) (lf 95667712540696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1130533258238197772) (lf 1433647) (lf 1433647)) (node (lf 134704738771155) (lf 9932505108) (lf 134704738771155) (lf 134704738771155)) (lf 2023543)) (node (node (lf 46731190509587) (lf 131951865233436) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447589) (lf 747687708499165220) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810587) (lf 16375513136) (lf 1810587) (lf 1810587)) (lf 3211529)) (node (node (lf 31337759301653) (lf 131952938975276) (lf 31337759301653) (lf 31337759301653)) (node (lf 11584834534455200006170) (lf 1044943975603830854) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7315693637) (lf 8560118003799113007142) (lf 7315693637) (lf 7315693637)) (lf 3424597))) (node (node (node (lf 11074084997) (lf 7822194185559232315408) (lf 11074084997) (lf 11074084997)) (node (lf 7046832167) (lf 9298239993616737894484) (lf 7046832167) (lf 7046832167)) (node (lf 1468229559387742214) (lf 8781713103371979554824) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 70926084202601)) (node (node (lf 6346382602072256233604) (lf 7084261378811794538524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071952929991475342) (lf 747682760227078164) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 118757322850326) (lf 48934106488855) (lf 48934106488855)) (lf 14020102025498824900668)) (node (node (lf 117108525703317) (lf 9297969747952281223198) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508519) (lf 1130511269750145062) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820701) (lf 140750776959046) (lf 6241820701) (lf 6241820701)) (lf 3440925)) (node (node (lf 101715094462601) (lf 117659421818926) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 1130534363923857512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047274567) (lf 1044953867785797680) (lf 7047274567) (lf 7047274567)) (lf 3539297))) (node (node (node (lf 2617434119) (lf 7084369458605781860368) (lf 2617434119) (lf 2617434119)) (node (lf 3154485291) (lf 738675560167014408) (lf 3154485291) (lf 3154485291)) (node (lf 1777801) (lf 8707601870102859120652) (lf 1777801) (lf 1777801)) (lf 16175177961)) (node (node (lf 96217938927759) (lf 6715398554930970476572) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583703085) (lf 137998776008726) (lf 7583703085) (lf 7583703085)) (node (lf 1777753) (lf 9445561710542689075222) (lf 1777753) (lf 1777753)) (lf 8658067569)) (node (node (lf 30238650343447) (lf 117658348077086) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 108862053597232) (lf 135802505322663) (lf 135802505322663)) (node (lf 778271) (lf 7305658340891777351716) (lf 778271) (lf 778271)) (lf 3506477)) (node (node (lf 1269907) (lf 105565196386356) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 8559928836122088685576) (lf 12685058205) (lf 12685058205)) (node (lf 9076870068535266164902) (lf 9076770962947600744504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619))) (node (node (node (lf 9739988966106397196292) (lf 123154966773776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90673421238059478307651620) (lf 1071941932593037320) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16107962512) (lf 134149948997646) (lf 16107962512) (lf 16107962512)) (lf 64328208916533)) (node (node (lf 1225005488064806920) (lf 9297978754052024352796) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1482805) (lf 2056240) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 140748495257636) (lf 15101272277) (lf 15101272277)) (lf 141304157438144)) (node (node (lf 118209782161559) (lf 9297978762848117375020) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 1130512370469748792) (lf 3825639449) (lf 3825639449)) (node (lf 1153045214564942040) (lf 8560181053094384680996) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522881)) (node (node (lf 855771350710796430) (lf 116560447045686) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 118756383326216) (lf 12953575607) (lf 12953575607)) (node (lf 68727060930605) (lf 8781713156148537688168) (lf 68727060930605) (lf 68727060930605)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 117661971955796) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922744) (lf 9445480638052814864392) (lf 140750441922744) (lf 140750441922744)) (lf 13503521126143666995246)) (node (node (lf 1946296333) (lf 100065759117336) (lf 1946296333) (lf 1946296333)) (node (lf 61026184060943) (lf 747682759824424974) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510599237781) (lf 135249863294996) (lf 121510599237781) (lf 121510599237781)) (lf 7986667575)) (node (node (lf 46731190509573) (lf 6641602572536254922782) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025301) (lf 891802896575283236) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826971) (lf 118759604551736) (lf 1826971) (lf 1826971)) (lf 3408145)) (node (node (lf 48932092846103) (lf 7084369475098456277038) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548443) (lf 1130537660177088582) (lf 1548443) (lf 1548443)) (node (lf 15638241477) (lf 9445777892120896274470) (lf 15638241477) (lf 15638241477)) (lf 3211609))) (node (node (node (lf 13221601413) (lf 9297933711458680799248) (lf 13221601413) (lf 13221601413)) (node (lf 3825606693) (lf 9298239994716249522262) (lf 3825606693) (lf 3825606693)) (node (lf 1630405) (lf 6051171644292049518604) (lf 1630405) (lf 1630405)) (lf 62129722695729)) (node (node (lf 774704907278172292) (lf 8855148809891132719132) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719405) (lf 1130522263658627092) (lf 3288719405) (lf 3288719405)) (node (lf 65426780905495) (lf 140747555733526) (lf 65426780905495) (lf 65426780905495)) (lf 141304224719085)) (node (node (lf 99516339626117) (lf 100066161770526) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 1130522264866586662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101305045) (lf 135254426697816) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 119309428007061) (lf 7896161322331974303790) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389140541) (lf 1130534364192292972) (lf 8389140541) (lf 8389140541)) (node (lf 7986798663) (lf 1153049056546455600) (lf 7986798663) (lf 7986798663)) (lf 3342691))) (node (node (node (lf 10134560903) (lf 9297978747454954586128) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 137997836484616) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 1062926485121531916) (lf 15772246155) (lf 15772246155)) (lf 7986913395)) (node (node (lf 711647915559436422) (lf 95667980976156) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362477585) (lf 1130522263792844822) (lf 4362477585) (lf 4362477585)) (node (lf 53332287332377) (lf 9445705825730765193238) (lf 53332287332377) (lf 53332287332377)) (lf 8657969217)) (node (node (lf 47830836371475) (lf 7084333445201925619756) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 127553751547952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269340830) (lf 9445480653445977653284) (lf 123160269340830) (lf 123160269340830)) (lf 3473717)) (node (node (lf 10478164998020038606868) (lf 8855401024664405458996) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091037) (lf 6789068426640514777096) (lf 16980091037) (lf 16980091037)) (node (lf 131957033582820) (lf 8781713129760258621496) (lf 131957033582820) (lf 131957033582820)) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 7084252369413516525592) (lf 84122371432581) (lf 84122371432581)) (node (lf 90673421238059478307602444) (lf 1130538755527983112) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916691) (lf 738668407435853838) (lf 14295916691) (lf 14295916691)) (lf 13724936101521842143284)) (node (node (lf 9731956873) (lf 8855301932278463594524) (lf 9731956873) (lf 9731956873)) (node (lf 64325255864357) (lf 16845946950) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008925627905638552) (lf 118758396592166) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3187075)) (node (node (lf 100615985488007) (lf 8855301941074556616748) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 1130537659237564472) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892581) (lf 8707908128071660404772) (lf 1892581) (lf 1892581)) (lf 3293509)) (node (node (lf 8191210140077751713934) (lf 131953610063926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 134149546344456) (lf 12819292319) (lf 12819292319)) (node (lf 139104396091627) (lf 9076897093423981297774) (lf 139104396091627) (lf 139104396091627)) (lf 6641512492847125954576)))) (node (node (node (node (lf 1409359877) (lf 6715326490739862650896) (lf 1409359877) (lf 1409359877)) (node (lf 126456052375686) (lf 1753174) (lf 126456052375686) (lf 126456052375686)) (node (lf 5704818693) (lf 1071931485487235080) (lf 5704818693) (lf 5704818693)) (lf 1080995317913796782)) (node (node (lf 3020136461) (lf 1245208) (lf 3020136461) (lf 3020136461)) (node (lf 91277957943850287122137102) (lf 1044920335231418382) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9003002018649834406084) (lf 7305739396888977145876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 135805928259798)) (node (node (lf 86321931657363) (lf 94568603549726) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 1107975678689460260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956932425629850) (lf 140749837434936) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178773)) (node (node (lf 48932092846089) (lf 100067235512366) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 1130533263338471512) (lf 1564827) (lf 1564827)) (node (lf 15906676901) (lf 882806686598234160) (lf 15906676901) (lf 15906676901)) (lf 3391835))) (node (node (node (lf 7231862348606289805445) (lf 8855220860888101011472) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046897701) (lf 138554572243056) (lf 7046897701) (lf 7046897701)) (node (lf 1630345) (lf 118756651761676) (lf 1630345) (lf 1630345)) (lf 13577380161132188991536)) (node (node (lf 17043571204103) (lf 6715389547731715719196) (lf 17043571204103) (lf 17043571204103)) (node (lf 4362477615) (lf 1130537656821645332) (lf 4362477615) (lf 4362477615)) (node (lf 122609976533143) (lf 747680004737122326) (lf 122609976533143) (lf 122609976533143)) (lf 9445872513900345000124)) (node (node (lf 7822122132367603810436) (lf 9298023791147809767454) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957911) (lf 1130534359494672422) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803997) (lf 140753058660456) (lf 14832803997) (lf 14832803997)) (lf 3490079)) (node (node (lf 972878684850667668) (lf 123156980039726) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094009373) (lf 1153059509691744372) (lf 4094009373) (lf 4094009373)) (node (lf 15638257863) (lf 1108016358136594480) (lf 15638257863) (lf 15638257863)) (lf 3211631))) (node (node (node (lf 11208351879) (lf 9298023783451228373008) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981860438154) (lf 1130511267736879112) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7315431437) (lf 9003074034455920082956) (lf 7315431437) (lf 7315431437)) (lf 16443662515)) (node (node (lf 783713206178758790) (lf 7822230220953321111580) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466419) (lf 1098963531296833558) (lf 1466419) (lf 1466419)) (node (lf 1549291054346977304) (lf 11006246948) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 70926889394241)) (node (node (lf 87421443301523) (lf 7896017206044386557996) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 138004682096688) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695256) (lf 1062939679261065252) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3391803)) (node (node (lf 121506572181645) (lf 9298239976024551850036) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 6789077433839769534472) (lf 4362592287) (lf 4362592287)) (node (lf 15906726091) (lf 8560262136579375169606) (lf 15906726091) (lf 15906726091)) (lf 3441021))) (node (node (node (lf 1138699) (lf 86871619387416) (lf 1138699) (lf 1138699)) (node (lf 130304812884133) (lf 16845471756) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 8781397854696597929998) (lf 1744981) (lf 1744981)) (lf 139104664461493)) (node (node (lf 10134659219) (lf 117658213859356) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 16846225512) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778315) (lf 140748629475366) (lf 778315) (lf 778315)) (lf 3260675)) (node (node (lf 6715326495144419672198) (lf 117659287601196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 1130512371275055172) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990887) (lf 828753594659766310) (lf 1990887) (lf 1990887)) (lf 3227975)) (node (node (lf 55528894341157) (lf 117660629778496) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568176) (lf 738665108900970504) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 132507057823917) (lf 7822104113566684741648)))) (node (node (node (node (lf 4630683653) (lf 6641602564839673528336) (lf 4630683653) (lf 4630683653)) (node (lf 2617548809) (lf 117661971955796) (lf 2617548809) (lf 2617548809)) (node (lf 125358554259588) (lf 8560117987306438590472) (lf 125358554259588) (lf 125358554259588)) (lf 1974385)) (node (node (lf 86321394720901) (lf 131951596797976) (lf 86321394720901) (lf 86321394720901)) (node (lf 131404458746023) (lf 698140415546802196) (lf 131404458746023) (lf 131404458746023)) (node (lf 9003002017000365523092) (lf 90170020102166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2072827)) (node (node (lf 117108525670547) (lf 95668115193886) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 137999849750566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402717) (lf 118760544075846) (lf 8389402717) (lf 8389402717)) (lf 3326231)) (node (node (lf 10330573028832560971784) (lf 7896071250339426730030) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 1153040262265569368) (lf 2056371) (lf 2056371)) (node (lf 9003074085041038983332) (lf 1062950674377408560) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440993))) (node (node (node (lf 2617319431) (lf 98965710602256) (lf 2617319431) (lf 2617319431)) (node (lf 7046832137) (lf 698140414741495816) (lf 7046832137) (lf 7046832137)) (node (lf 1613961) (lf 140746884644876) (lf 1613961) (lf 1613961)) (lf 141303419363561)) (node (node (lf 87420906365067) (lf 7895981168451274506268) (lf 87420906365067) (lf 87420906365067)) (node (lf 62126769446959) (lf 738675561106538518) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571222) (lf 1107967979624464406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1720445434319323198)) (node (node (lf 7822230220957885309060) (lf 138549069316126) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669479) (lf 1153012774474874918) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 135256305746036) (lf 794719) (lf 794719)) (lf 3375405)) (node (node (lf 237595) (lf 100067638165556) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 6051171642093026263048) (lf 12953559213) (lf 12953559213)) (node (lf 16040911015) (lf 7305793459875714990136) (lf 16040911015) (lf 16040911015)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 116557896908816) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 1130522262853320712) (lf 59926672416805) (lf 59926672416805)) (node (lf 1495254456089477132) (lf 9529851918) (lf 1495254456089477132) (lf 1495254456089477132)) (lf 9224480056519836713138)) (node (node (lf 26939175854089) (lf 100066027552796) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308936883) (lf 16845668388) (lf 16308936883) (lf 16308936883)) (node (lf 119311441764505) (lf 127554355527716) (lf 119311441764505) (lf 119311441764505)) (lf 141304224555201)) (node (node (lf 100615985504407) (lf 7084369473998944649260) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543159) (lf 140747891277872) (lf 4362543159) (lf 4362543159)) (node (lf 15101321433) (lf 8707691955289546227748) (lf 15101321433) (lf 15101321433)) (lf 3375425)) (node (node (lf 990895282651873420) (lf 9298023804341949300790) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516151) (lf 91268592222216) (lf 516151) (lf 516151)) (node (lf 9224444023324234301610) (lf 9076843038133824847960) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359103))) (node (node (node (lf 13624254603) (lf 7895981166252251250712) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 85221546786828) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 8781541969884674048014) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513849524)) (node (node (lf 14161207443) (lf 9298113862040845713436) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 16510050422) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827037) (lf 14496235568) (lf 1827037) (lf 1827037)) (lf 3391749)) (node (node (lf 7896026205551489900678) (lf 116559775957036) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516157) (lf 1130533261996294212) (lf 516157) (lf 516157)) (node (lf 7315726437) (lf 1071947978161651750) (lf 7315726437) (lf 7315726437)) (lf 3391821)) (node (node (lf 98967590576260) (lf 138551351017536) (lf 98967590576260) (lf 98967590576260)) (node (lf 11806492703664705568816) (lf 9002749773083725561864) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1080994218402152620) (lf 6346382602065745772560))))) (node (node (node (node (node (lf 1138821) (lf 85771570872336) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 8560036922513145774088) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7584210991)) (node (node (lf 1155085) (lf 9297942723055982067736) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 698140415144149006) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311307530389) (lf 101165002326036) (lf 119311307530389) (lf 119311307530389)) (lf 7986896983)) (node (node (lf 29139004497941) (lf 9298239962830412316700) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 90170355744804) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827027) (lf 16509747248) (lf 1827027) (lf 1827027)) (lf 3326217)) (node (node (lf 48929945346069) (lf 138550008840236) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 1130531063107223622) (lf 1564861) (lf 1564861)) (node (lf 7852564549) (lf 9445561719338782097446) (lf 7852564549) (lf 7852564549)) (lf 3539285))) (node (node (node (lf 13221568645) (lf 8264916043329066860560) (lf 13221568645) (lf 13221568645)) (node (lf 3825524745) (lf 138552693194836) (lf 3825524745) (lf 3825524745)) (node (lf 15503909063) (lf 9003083039456151584776) (lf 15503909063) (lf 15503909063)) (lf 62129856913457)) (node (node (lf 702640716170477700) (lf 86871887822876) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 85222083657748) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254295) (lf 127553416003606) (lf 65426915254295) (lf 65426915254295)) (lf 14020102025498824769596)) (node (node (lf 99516071190661) (lf 7084369466302363254814) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 891803996086911014) (lf 65424767508503) (lf 65424767508503)) (node (lf 1024093) (lf 127557845188696) (lf 1024093) (lf 1024093)) (lf 3473693)) (node (node (lf 119309428007063) (lf 131953073193006) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575925) (lf 1130537662458789992) (lf 4362575925) (lf 4362575925)) (node (lf 7047274535) (lf 1108004263508508720) (lf 7047274535) (lf 7047274535)) (lf 3162467))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (node (lf 7181017131) (lf 747682759421771784) (lf 7181017131) (lf 7181017131)) (node (lf 1908873) (lf 747674507178983436) (lf 1908873) (lf 1908873)) (lf 17248952557)) (node (node (lf 96217938911371) (lf 7084333436405832597532) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416605713) (lf 1130504671606538262) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348821) (lf 8560181045397803286550) (lf 53332287348821) (lf 53332287348821)) (lf 8658067553)) (node (node (lf 47830836387863) (lf 131951999451166) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 138001997414448) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321431) (lf 7969741127546529169444) (lf 15101321431) (lf 15101321431)) (lf 3457327)) (node (node (lf 1269899) (lf 117659824472116) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 8781289765007005958152) (lf 16980091061) (lf 16980091061)) (node (lf 1908841) (lf 9445705844422462865464) (lf 1908841) (lf 1908841)) (lf 3277175))) (node (node (node (lf 84122371432583) (lf 131951059927056) (lf 84122371432583) (lf 84122371432583)) (node (lf 90673421184014633310388236) (lf 1130534357481406472) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839167571) (lf 135249460641806) (lf 5839167571) (lf 5839167571)) (lf 13724936101522781798484)) (node (node (lf 1225005488064790536) (lf 105563585773596) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 31339638579237) (lf 12349300792) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709622493337) (lf 11140464678) (lf 123709622493337) (lf 123709622493337)) (lf 1157563658807279808)) (node (node (lf 100615985488019) (lf 105564659515436) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543129) (lf 1130522266074546232) (lf 4362543129) (lf 4362543129)) (node (lf 942181) (lf 9002902910864219226148) (lf 942181) (lf 942181)) (lf 3547567)) (node (node (lf 999886538786652302) (lf 8855401025763917086774) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 127552476479496) (lf 12953575599) (lf 12953575599)) (node (lf 7584194605) (lf 9445795942803289505896) (lf 7584194605) (lf 7584194605)) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 9297861653864642740240) (lf 1204363) (lf 1204363)) (node (lf 100067236438150) (lf 1736788) (lf 100067236438150) (lf 100067236438150)) (node (lf 140750441906360) (lf 972852292208689160) (lf 140750441906360) (lf 140750441906360)) (lf 132507192090799)) (node (node (lf 3020038157) (lf 9297978751853001097240) (lf 3020038157) (lf 3020038157)) (node (lf 61026049777679) (lf 1130494775464869902) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771093) (lf 140747421515796) (lf 134704738771093) (lf 134704738771093)) (lf 13798700558169410289718)) (node (node (lf 46732801187861) (lf 7084324430306089467934) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 972867689868099620) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056403) (lf 127555697705016) (lf 2056403) (lf 2056403)) (lf 3457297)) (node (node (lf 31337759285257) (lf 100067235512366) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 1130538759688732742) (lf 2056381) (lf 2056381)) (node (lf 15638241445) (lf 9003083055948826001446) (lf 15638241445) (lf 15638241445)) (lf 3277145))) (node (node (node (lf 11074183301) (lf 6715398548333900709904) (lf 11074183301) (lf 11074183301)) (node (lf 3288637449) (lf 138552827412566) (lf 3288637449) (lf 3288637449)) (node (lf 15637995717) (lf 639588116121894924) (lf 15637995717) (lf 15637995717)) (lf 70926084186161)) (node (node (lf 774704907479523460) (lf 86871887822876) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416622125) (lf 1044920335634071572) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151126) (lf 7305649325995941199894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224719037)) (node (node (lf 117108525670533) (lf 9297978755151535980574) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 1044926383417786406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980386013) (lf 140751984918616) (lf 16980386013) (lf 16980386013)) (lf 3408159)) (node (node (lf 119309428007049) (lf 116559910174766) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074925) (lf 1130537662727225452) (lf 4094074925) (lf 4094074925)) (node (lf 6912794663) (lf 1071986461069115440) (lf 6912794663) (lf 6912794663)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 7822284257551779889168) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 828747552714588168) (lf 15772000427) (lf 15772000427)) (node (lf 15705137290) (lf 1107962482066325516) (lf 15705137290) (lf 15705137290)) (lf 7986896947)) (node (node (lf 783705509597364358) (lf 9297942725255005323292) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7583834161) (lf 1044920335768289302) (lf 7583834161) (lf 7583834161)) (node (lf 1549291054346977364) (lf 9076843001849941131286) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 8657838145)) (node (node (lf 47832447049751) (lf 95669054717996) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 138004279394352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 828752495148138532) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 10478164998020038606860) (lf 117659824472116) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 7969660047360073564168) (lf 1564735) (lf 1564735)) (node (lf 7449976939) (lf 9076897063737167347768) (lf 7449976939) (lf 7449976939)) (lf 3375485))) (node (node (node (lf 10268778629) (lf 85772107743256) (lf 10268778629) (lf 10268778629)) (node (lf 130303739125925) (lf 1153006725885853704) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 6789140487533087719438) (lf 16309215443) (lf 16309215443)) (lf 139104664576213)) (node (node (lf 9731940489) (lf 105563585773596) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864341) (lf 14496235547) (lf 64325255864341) (lf 64325255864341)) (node (lf 778333) (lf 127554489745446) (lf 778333) (lf 778333)) (lf 3195139)) (node (node (lf 118208171532423) (lf 105564659515436) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 1107986673805738040) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925349) (lf 8781713118765142343716) (lf 1925349) (lf 1925349)) (lf 3342661)) (node (node (lf 1351717) (lf 9298239977124063477814) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 135249057988616) (lf 12819226783) (lf 12819226783)) (lf 132507057873069) (lf 6715299469142098378768)))) (node (node (node (node (lf 4630585349) (lf 7084261372214724771856) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1835104) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6778560517) (lf 1098953083654111240) (lf 6778560517) (lf 6778560517)) (lf 131957436268718)) (node (node (lf 86321394720907) (lf 7896161310237346398232) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218744414351) (lf 1130533258372415502) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117540287063797563540) (lf 7969822183543728963604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 135805928259766)) (node (node (lf 99516071190675) (lf 9297933719155262193694) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 1153011674963247140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 108864805060676) (lf 1810525) (lf 1810525)) (lf 3277077)) (node (node (lf 10330428896601853558792) (lf 9297978763947629002798) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056383) (lf 1130534362850115672) (lf 2056383) (lf 2056383)) (node (lf 16443547845) (lf 891813885987192880) (lf 16443547845) (lf 16443547845)) (lf 3318163))) (node (node (node (lf 1105927) (lf 95667175669776) (lf 1105927) (lf 1105927)) (node (lf 7046733833) (lf 698134917183275016) (lf 7046733833) (lf 7046733833)) (node (lf 15637995657) (lf 129751768203276) (lf 15637995657) (lf 15637995657)) (lf 132507192107241)) (node (node (lf 25840603766799) (lf 7084324429206577840156) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 1153059503249293332) (lf 3288719377) (lf 3288719377)) (node (lf 135804116066455) (lf 9076545764274534137878) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513899808129212)) (node (node (lf 7822230220957885309074) (lf 117658348077086) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015777091751) (lf 1130537658029604902) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980353181) (lf 135255768875116) (lf 16980353181) (lf 16980353181)) (lf 3522847)) (node (node (lf 7969822186296669536392) (lf 131953073193006) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389107757) (lf 76974940848136) (lf 8389107757) (lf 8389107757)) (node (lf 15638257831) (lf 1153052355081388080) (lf 15638257831) (lf 15638257831)) (lf 3285391))) (node (node (node (lf 13355835527) (lf 131951059927056) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 891797947497889800) (lf 1417261) (lf 1417261)) (node (lf 1495245658788495372) (lf 8781325797102559870990) (lf 1495245658788495372) (lf 1495245658788495372)) (lf 16577880275)) (node (node (lf 1187857) (lf 7896017197248293535772) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 1130537656955863062) (lf 3691421747) (lf 3691421747)) (node (lf 1549291054346960920) (lf 101166076067876) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 70926084087873)) (node (node (lf 100615582834835) (lf 8855247897879028072492) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 138005084799024) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585337444088922204) (lf 1098968476816900132) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3506491)) (node (node (lf 846763051944411276) (lf 138550545711156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 532543) (lf 7969669054559328321544) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 9003056051943247773766) (lf 15906726059) (lf 15906726059)) (lf 3473789))) (node (node (node (lf 1006739467) (lf 86871619387416) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 738675560435449868) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 1071934784022118414) (lf 64327403610181) (lf 64327403610181)) (lf 139104664330421)) (node (node (lf 12013707411) (lf 1277980) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 15838961772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 680011) (lf 12348489776) (lf 680011) (lf 680011)) (lf 3293443)) (node (node (lf 7895918115861830975622) (lf 131952938975276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717040857240) (lf 1130522266879852612) (lf 101717040857240) (lf 101717040857240)) (node (lf 1990891) (lf 972868784883105830) (lf 1990891) (lf 1990891)) (lf 3260743)) (node (node (lf 55528894275589) (lf 123158187999296) (lf 55528894275589) (lf 55528894275589)) (node (lf 96718788228421268288241712) (lf 6789140484234552836104) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139104396091565) (lf 83572547584016)))) (node (node (node (node (lf 78582687194285503361908741) (lf 6715389541134645952528) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 7046750245) (lf 9298122900026426048596) (lf 7046750245) (lf 7046750245)) (node (lf 1630279) (lf 9445561702846107680776) (lf 1630279) (lf 1630279)) (lf 62129856946281)) (node (node (lf 95117487743109) (lf 138548666662936) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 10403086356) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834291348) (lf 10066722838) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2056435)) (node (node (lf 117110136283283) (lf 7084360459103108497438) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 828753601303609382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321693) (lf 127556637229126) (lf 6510321693) (lf 6510321693)) (lf 3424537)) (node (node (lf 84122774184073) (lf 8855301942174068244526) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 1153059507812696152) (lf 1400987) (lf 1400987)) (node (lf 1892455) (lf 1107986671322202160) (lf 1892455) (lf 1892455)) (lf 3473761))) (node (node (node (lf 4764803079) (lf 7822230214356251344912) (lf 4764803079) (lf 4764803079)) (node (lf 7046897673) (lf 1130485978969063432) (lf 7046897673) (lf 7046897673)) (node (lf 15638143173) (lf 6125057699778824273932) (lf 15638143173) (lf 15638143173)) (lf 16175194345)) (node (node (lf 96216999387275) (lf 8855211860285916020764) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695688721) (lf 747682760361295894) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076770979996205891734) (lf 7305739397988488773654) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1720445433782452286)) (node (node (lf 1237015) (lf 116558836432926) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 101165472088112) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338079) (lf 140753863966836) (lf 6510338079) (lf 6510338079)) (lf 3391789)) (node (node (lf 253979) (lf 100067638165556) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 6124958618387998687240) (lf 12953559197) (lf 12953559197)) (node (lf 16577781959) (lf 7969885253729721565240) (lf 16577781959) (lf 16577781959)) (lf 3195253))) (node (node (node (lf 7305658333200028598407) (lf 9298113855443775946768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 1044920334828765192) (lf 59926672416781) (lf 59926672416781)) (node (lf 1974497) (lf 118756785979406) (lf 1974497) (lf 1974497)) (lf 2007157)) (node (node (lf 26939175837705) (lf 7822239228152575868956) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282388627) (lf 11141341222) (lf 12282388627) (lf 12282388627)) (node (lf 15101272279) (lf 129753378816036) (lf 15101272279) (lf 15101272279)) (lf 141303419248833)) (node (node (lf 118208171548823) (lf 100067101294636) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 140754333728816) (lf 35737953558553) (lf 35737953558553)) (node (lf 17248821471) (lf 9445561718239270469668) (lf 17248821471) (lf 17248821471)) (lf 3408193)) (node (node (lf 8117414155484147122316) (lf 117659958689846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 9127198728) (lf 4228243487) (lf 4228243487)) (node (lf 1941613) (lf 9076870059731589120088) (lf 1941613) (lf 1941613)) (lf 3383707))) (node (node (node (lf 11476787339) (lf 94568200896536) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674252) (lf 828747552983023628) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632900) (lf 82473304375316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1103514964915290292)) (node (node (lf 14161436819) (lf 8855401011470265925660) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740181) (lf 16846340214) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810643) (lf 15570108464) (lf 1810643) (lf 1810643)) (lf 3416479)) (node (node (lf 7896026205551422750854) (lf 9298113870836938735660) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499755) (lf 1130537660042870852) (lf 499755) (lf 499755)) (node (lf 7852597349) (lf 1098969576328527910) (lf 7852597349) (lf 7852597349)) (lf 3457357)) (node (node (lf 125356406571173) (lf 116561118134336) (lf 125356406571173) (lf 125356406571173)) (node (lf 11806492703664571351088) (lf 9445471630853560107016) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 1135039063399415980) (lf 6420169578360718196752))))))
set_option maxRecDepth 524288 in
private def p26857 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cae19e8f298b820842793c47f1e4b1e6c3c1c7d30f053c8e2c087c49dd33ab428a80fd08e539a602e8e68892312447744f21878e0e9276bc059068e3b5a78fc4a508493c7619d8e609e1f01f428a4e9f80ae10aa3e5c5c11e1d1f0e2ea8514890f121c28a47a98c1a15ac3da87cd0f511e4629e8e9e8f1716a42e7868f15361f0a335c58708fa19aa384c7cb0e111d4e3ef87530709134e0c8847b09a51dc632886948b5716ac211449f8ee21f2c3c584d28937126c27f849e8e3b1c743ad87908eeb02ec38587749e3714d40ec4f198b66173278bc39905413c562e6857904a6183c153476b87ca0d241c48404860f0c341bd42ff860e0bfc1d244d78ed611e43e6878d09ad3c4e19a83a49e0700fc7814f118caa0e921a0c341068a0e9254dc7cd0f5215aa3b6ca9b0ed93c3e19e82149d1b005c20c463783423a3230ac6370b621852786c6371cf912d625a85149e171c443974f0984a60e92783c01709813c162db87189e0716b425184249e03398c3b94eff8aee186a260c58708ee106225fc4bf0a0e130277ec4dd08d212f23e2c47908310d462d684ad08490d3e1a7839106a11c2e3e2870a9df7002400281748e3700140bb431f8f6e1c6a18dc31f07120c6a730c05d1cc13be60928535093105f60108073001602a20bcc17d001a05e277bc3610d0533966728ef719ba08cc6874ef7846e08fc66b4ce597ce2f8411a8bda991f34fc67282f1191d3bd601581fc9de70f5429f84f08d0722241b389c48cfb03d409946018d0615c433e45ff8c0215bc2ff4ef1888a1592777c527011e3a942f582691ddb1f5c3a1c7bd0e853bae2cd82049dd3122428a4ee780f20292772c6510cf53b8e32885970cf53b861f683ef042d3b7e1f583489dbb03d40bb4edb81ea04e276cc079019d3b3e03c80a88d371a7437246998d3215d434d411d823a3b3a76bc5c1042d3b561f38e6e8fd31fa43acc3850ece1d62769c3310fc71f8c3a8c7c90ea13b462cb841d0a6a124c1ff4ecf8a6a0ffa766c6970d2a0d1c25d4ecb867e12ea0eec1c103b93b2603c80a69d8f071c0e080a68f7f1f343df4ec580f20332761c24d00213b061f384048b5f16bc2114ebf85b20e9275ec5bd009e084a75dc00d001e033275cc24b05411e163e487849d6f16c42e647d187a60fda37fc7d10dfe3ad63cd85549d671f2c3b84eb19d623acc677821919b93ace118822519a53ac666a8cff043e339a757c5bd0af13ab634f86530a293aae33b86b4815f03d409a40ab8156001c057461987da1862278c4f10aa93aa60df83db028a0782749c3d31d253a9e339866f0af13a961db85eb0d5138662ab84f187f611763d087a30ec507a60e181e888b31164278845c8de3149c2f18e18827b06f42aa847b039904de09b80090279103e01285990616080a206c40f070e1032377c0030de21bba751c5d9089d3a8603e80a8896f016c25b4e9f8aae3a7635f8e9b9c161e6238fc7c90e3d12de25b8e6c8e330cec10a448f891e13b237cc6f90e313a662db82149d2f162c2e64e9585c20e92749c3ad07f53a466fa8e8f811e2302746c0f502f53a2e01980109d13092c13c4a9b8df21f0254cca9b15321452743c0f7074902160e380848f1f1edc3c74e758102033239bc5bb0b860a8a381c7370aae1c0c3d2472d9cea1cb2742c603054d3a0e3cc85569d0316542fe4e7f801e05d273ec5d30c2539ee2e082149cf303d40ba4dff8a6237fa73bc3c903b539d63ef87989ce704bc08e80109ce3046409480109cdf092c15341db8a6a076a736c5bf085539ae72e85569cd3170c2154e678b86085a732c3bf0815396e1e0840a9cab070472d47178f6e1c5a268ce5509a11ade34e86b69cc71f343b54e618b86085272fc7110f351cfe3e9873e9cbb38543cd47898f461e22728c1c11ca1396e1df81dc9cb30ef471c4e5789a639563b587cd0f19394629b8e509ca7070c0e380cc9ca30f340ee47b98f7218ca727c74b0f921f52726c5b90c25392e12582a29c9315b434b4e478aea15dc3094e458ada15bc3094e439bf21f62720c0870bbe38e23eec5b90d2d18d63e885e50dfe1eec31a47b98fba1f7c3dc4e3f877a101271ec36f1c0d38ee1a98399055538e6125827e9c6f38ac1fc47238ebe1c463e987228e031d8c07187010e2107ae06481ea9c6b1d7c3a4c7d30e9112be23384ae9c2f385c31a4e3385a60fea718c2d91c5f092c1e183a49c5b06f429581cc8333040c0cc4e2b9c2a1d7a714c3c502460ffa713c1dd03b20f1409c4e258412339a711c52b0d4d388609581ba8c33070c0ae81e88c2f38041fe40d38c2e15cc30c40d181a2002c06947a78fd20fdc3b2c7030ec91bb637687a70ad51f963f287478f7a1d1a70fc0f5002138760e181ea9c3711a424c4e198c661aa470bc7bb1c2b1f4c3e84e1380960332708c75d1c1f1f7c3964e0d8fce1cd63d187349c171f7c3ee4e0987120d2a703c3bb080938161e1827a9c070fec700c7dd0fbe1d726ffc3c903b937f629f893a9bf70f4c1d581bd055e0fec0458763039e37e638087289bef038c386c7230fa61c326fac095011a20aa6f9c5770ade0f3429b83ff03b61ae4091867e83b7070409281da87ff07040ed43fd87fe0df41fe4df1837a147c1d581cc8ab706fc29f83d503c115662ad84ef0ab137be1af83d107f917762ee839f0a29) (q (ReplayFast.packedGroup 6 0x102a821c055041d4106303903f87c6151435f503d8246075a7f4c1031fd140ee1f38e3ca0430ed47df86630e561f6c8104f998b223e642fe50398dba1ada81bc5270d5140d61058376a0670acc7ef50318cb23e6a817c3bb1f893a160588e84a05b01641074741875e0b5c1ac81f105e61d04136502b8b2a07fa814c2090521393e72782f49f7b14b47de502788b613d42a85025858a07c4132838305e9408e2cc85950d7140862f585270d55407e1e686b6a03b149c752501b8be63a847e75019879a076a3a0c74b0e813f263318fc8a02f040c240501584163b7a809c5f50bdf17bc2bc4fd987ae1af26b4c3e51ad11eee1d986630d4d18ce3dc863309ea3f643dd4ff987963fe2806c09f201940461b082cf07ed403e30386bea01b0264008500b85b20c62804ce2b0d51401e29786b4a00b14c46ff83ff0052026c08a80109f930ecc7e486a68ea31d443984ff98a5e3fe2801c5bd0421400629883fe9fff01541534ff787923fda7fec46d02013fee10e8d788f0f1cac3c34ff98db23f727fbc5311f653fd605081d704fe09e40908ff09fe709e47f8c59504053fbe1de8fc49fdb11a425d4feb814239427f4c65f06310cbe104832e9fcf02840eb4fe58a8e13842b24fe382560c627f0c05500213f7e30387b89fbb17dc35b4fdb8efe15423dcc7b90d7d3f663aa845a9faf152430c4eed9dda09927eac3c11f893f4e1f186bd1fa338340f14fcf9d5a19fa7e6c68d14553f2e08381cc9f93393c17b4fc7873209ea098c13107fd241e2f589069f8b0f9c2054485890a14527e1c5311d553f0634686bc9f7b151c7de4fbf875e148404a81d1821e07427dec4d90ac93eee2db82108f131e243f34fb98b3207fa7dbc44f0a293ed63eb877d08b53ece05081dc9c0f0f941b48e069f6300bc0fe4faf827e1a141a64fad8b1e07fa7d5c5311ca93ea629881dc9f4f0f941b684089f4b023c05b82b103c63e8e071870f0e653e861f58f3105553e7e0cf8edc9f3b009410041d5805204ec0e081d50a29387e0298e1e9e4319fc33c82d91e413e6e07b82e2842f015410b4ecd88fa3b323d1c0550f453e662bb867e9f2f0efc202473d8ea61cf41344f95802a1f127c9c02b04013c063ae83fa8b5f3c042d74f81805e3e027c8c54b1c393e3e1d286558caa0b8a38cc0590e313e3601785990626080a7c5c59b006610727c4c3e51c793e1e12a83a49f0b15dc2b7867e9f0703d418481389f03163c7bfc30904053df616c834c9ef7170c1094273860a09ca7bcc59904053dde16c83eb06993dd627e84bc9ee715b41004f718256386a7b7c15902013db6012804f1ed13dae2c78200896b12c425a427384e607f27b4c5b70b1e3d9e10a821304061ca41004f658b36080a7b1c3bd080a3d861c9827e9ebf166c100449f9e3e129424f4f2d81e601dc00c8f2c9ebb01340d280729e5b3cb478f4f5b804a07f26b5c86110ca353e263885c842f0a7c2de82168f470a7c3d1448d9a9e12946b54487891a121a78fc0471e3d35a61b6840484e309c42eb8d689eb30f9420347758aaa1bd43cd4043808616ac14687749eaf0b6418a4f558b82084a7a9c4cb10c13d4612985789e9f1ec42e4460d851a1832357c6af0c013d36249841c9e9715cc2fd4d6980f60952657cd69195d3d261f4840a9e8f11d42764f45913a132c5154f439c8a3ada786c5b11e193d062c485cc9e7f1c446f84f3d8716077279dc30d0929135e26b8ebc9def16ec2154eef8a5a125a766c58708311bce37980ba9d570efc1ff4e2787d207926b5c4ad1ad5353e65884a3196533667138cd88f570b6c080470b8f56356c6a182251a9d1bce38586f29ad312942538d689d4715240f34e3b8f5e1722713ccdb094a32726f9c3eb1c751f7e496835912451f4e03e8ea28f9b169421147c9812e00423e3ce471cf51ef636f840c8f6f152470e47ad8a6207623d5c7ab1aa608846a447ab845208ec6a047a38b7a084a38bc717000504f628f813c8f43170476647978382389a3cac3b71ddd177635085dc8f271a846f9478187e63bda3b3c69d1d5507360de81cc83c706fc0f141cf837a073a0e8c1bd03a1072e0de81ca83c306fc0f041eb87de07aa395c7670e551c4e3b387128eff1e8c3d0475b8f461e0237dc75b0df51c1e3ad87068def1e5c37b47798f2e1de23bec7bd0efd1ce63de87388e1f1ef4387474b8f921d2a37ac7d30de90e163e98384803f1f4c00f47558fa61df227dc7df09f51d3e3ef874e8e771edc3e342498f9a09222b5c7ad0ad51bf63d5856a89f71e4c27d46f58f2a13ea1c2c7550709092639d8248803f1bf400f40038dea000a379c6f300051bde37b80028df71bec0014f1b83823c6a2d5c0430b5516be02485ae9c7f0f9c71f4dff838237fa080c1c50201197634f865c83af07040eb41d9838207620efc1c103bd1ad634e86b48d671a7435941e78386079a0f6c1c303d907960e181e48d731a7435c4e238772388a1a3c059068d3c1602c8f049ccf01747334f3988d212e2799c15500210a0e05e801084fb09f41c582829e47187c2e44ebd803a3c8a718c00f01491d5e2e985fa8e530fac718429d8e520e143d187568533013c75e85bd05320a747994f37809e1f2a79ac4ff09713cce10a8f3186660e92797c2bb110939ee2dc8694868f0d1c73d4f2d8dde1dca38ec71d02a1) (ReplayFast.packedGroup 6 0x3dac2c48203006e29041ca839b148a0d3452585cd1e1a190c56d86bb15e5292e1cf839500aa084478682a6948b16241cd8511061619742f7c5ef0b99225e0158896947300dc3b685b71472292c522822d149e291c5378f0d14ca1f2c35d8a6a947300dc3b68a39160e2c242db8a47162e3c343e58b130d762c52523c589148d28e62db8589046608bc59f8f0d0f96291c51c47cb873e0e547958fff0f9528e67868b5d16a61aec5ac476d960a2c6c583821d149519ae3b6866a935b05940da49a3833e01ca44bc59504ee080201bc89715be013c01b8ae3135a28e244bc03715ce0884571447d81d2009a01bc47d006e01c40378ec7004d11f60358037873e0e542828511006e225c025804f009a0a8455f8ac3150e089410c8289159e2af47c0840f08822a7456a849d159211f44d14897804e008484d4037806e0014010802680d312b44d24037806e03bc0348026807b225c5754037887a04fc28685050a2201cc2228447086a00dc025804f097600f424b8aa515461654100827716162de45578b85112e2e42585c5a7044a2a4453e8b49168a3cb45534aa38a22141424b850d027e12ec5518b0b161a225c587821f17212c365c2821f16192c2e585821f16f12a8e557821f15452a962888505092e143409f84bb16562c9c5918aa5112f129423c8187112d2cce1cf838d0382071c05380ab005609ea597c54503c52c7e29583b90d512bce5ae822316792b6e5a9822316652a2670883f894f301747bd4a778ebe0fd23b0c7430ec129ce6fa880c94bf297c58d823d165d297e111822b1699296e11c8b1e8e2f1c5c0894a578c8a1732529c02715c629cc06d80df1512012c5204027804e426c0128a5714a62b8a52bcaf3088e009a529c23115b5291e32185cc94732b6c1168ae68c2b174c30a49ad804a426a2eeca7715c6177452f402794ee009c57940d584722da2013cb6115c6009c1cf838d0b12191484c827901aa173453281c7038a3a2c1cf83950b6e16d42d9909b148e0a8c017828b088628e45358a5714a61434282851114b612e424b8479094626b206acae301aa2d8485185b70b6a29e2851cae301aa0e7c5b08395054e10cc1098a79844629e45998b2700862a3206ac0270c8a16245b081c7073e0e540e180d521433c54151509f871a0e542025099804e191479dc5890bfa15cc2e64b09845e08e45844f158b6e17325b0ca7715e63c340134a7f812a206a53bcae3047a290251ec0d501e128de2dd8612808701dc06d8042884b00fc21247a38ba63aba01ec1c50382141428881351e7604ca01dc03f007a00ec5a28b1b1e3a2b0a289c23f046e2cfc7bf8b0688230a3c58d402795c62bdc84d84111482144c013845515d5144e51b802514ee08c42238a82882329cc84d84110a2517761118b2e8a2708f422a8b79006610fe1178b10882308bc2088061160a07140e38e8b044611545914411847210442d8825f071a0e7c13f83950f46084c289858f087e15dc78a4513871a0e7c13f850d0a222c2478287cb157a2c542218b0f097a129c4c1443f838a071c745858f1d5e2d841cd85110f9628f2208c38d073e09fc289850d072a141428885dd213e0a8c208822f047a08e421f839b0a2229dc5418a7f0b1e16dc3e59098887f1414289909b0a1a14442ee839f072a427c1518411045e08f411c843f071a09fc850845516f142868508b6188aa2d82850c5b7073614443e590a30b1e42662bc8a3da132197221fc03308762c42208c39f072a427c151850d0a22426c1c6827f214e28dc12f90a908224284118822d14be293c78287cb147a29ac217843f14ae12ec2568974a153429c51b845514a5429e1cf8395213e0a9c07681c703860e7c1ca909f019a0a9a850d0a10066009c52250a194a60094585509fa13e428456d50a58a7e0dfa850d0a1213e2c141178231042616dc52f50a194e6426c84f80272142428e22a8b0aa143009c118821908aa2de459185b70425427e0e381c51d16426c012909f146e088c53c82130b6e08f4541509f88aa294c1118b23042616dc11e8b7895332a64146828916652a66289850d0a0a1444546828b153142761ea83f8960b2c1410c822f148d2c1658282231489426e0e281c700211d9e29983c70ecd426618581fea12f02540e750958b26164424a4e378daa147471b86a8a12714d404080790a2a0e3c0ee50918a3e3f2a847ce51005241520b7c16902de0042846c53d037a147c37a508b88d2136c24b508984a20a9a843c5f30bda15e233ac6710cea15e2842c2c300c6039a841c3ed0a9605c40f450818aea15b433f507f8a3e41aa83ec3ed02ba079283dc54b02be079a83cc54b02be07a283bc3ed02da079283ac51f20d641ce72f8554a0e3147c835906f9cbe155a836c55901c61c4e38987a486ff078c136c72d0aa9099e136837f04cd417626e905ca0d70ed404581cea0d317542275067879a1ad282fc4670992120a80fc537203d415629b9054a0af0ea4157905e855314dc82b42a585520e4c1525065824a3c6a81ec3c52079418e28d8ea58dfe3a92830c2ad20bf09141344db98c0236e282ec125092d416e0b181b8a0b314c47145057824641561e683fea07314bc81c5053855a1d02828c24505621e52827c6c3081941362388100a0970efc6b4504987821b747d3504787821ada822c3c10dba))) (q (q (ReplayFast.packedGroup 6 0x212873c3b90fd543961dc8e2ca1c71b84206508587c61514842903e9c1b0f8c70650e185b20d2286fc26f074943760f480531c39436e1e1812d0146075a86cc07321a6008c0eb50d78f9e382c54e50d599ce31741478d02a1a700840394a51a1a2294411d8a60a1a329345a0823f169d2f16026817497870e6413c4bbd977a2f0c11a8bc496e72dcc5d5823f14e1433e2e0805504253b660258ed89df73bec0268072a19b150c1f18a9d029e4212717c3df1c5d432e8658233044e334a865cbdd04362f6a864d0c90452089c5f350c999de08fc5ee50c78ae21732862c3010749430e6c38c0d04663532666cdc7199a06246104e0d84960a8472580b10c06383459750c1841a0a8a7aac04f1ea942fe0278214a17b002c0534e2f8c0e385c706ce0d207d2cf61f78e2e8beb17d459e50bb814609e285cc5451d5138ee3768e3a9e533ca4733820f00b212fa85bc3d106be0fe285ac6e51a1142ce1d686a68d371a6c58150b18e861cca857c24b078e17dc35c830b04f528c63668a30a15b04ac18d50ab86d626b2854c5df04d1429e7bd87ea9bef02346fb50a387561faa84dc2cd1a11426627f84baa12f012c02981b2a127058c21484bea10b38340f04faf954e3ebc0f050678e220b1c3af83faa0bb40fc7428b2ea0af02c415350398a2e38a270bc5451c2d3cce0ad8f32a06f05547fe50339c220782807c0d118b940161ef81e29fff071416d8e2e9fd3138c0dc4f2d81923cb25b7c0b707be2dba7f0c7430e4d3f4e0fc8ec89f97387403c8df49f830aec62e4fb380b2084a7d2c67906313e7e08d812d00213dee39183fa9ebf38441fd4f4d86362c1424d4f2d818e0042791c1170021197616e865c8cd719ac5874eeb805e0802770c2db00213b361518e8b054d3b1e1ff8e6b03b93a4e7a883a49d17015410a4e6b805202a272dc1dd07fe00a47674e538e460ff23cac2c70f2938de16e83a49c2f02dc0f14ba387862e8a6fac1e91c3a014c0674c739c220fd2636c02d08392f06007817a977f195c2bc4ba9809e083a5d1c27b17230bf41d24b8585763a4a55ec535157911ae235849496f31d941fc4b6f8a86078a3cac3ad203a1e543ed83810eca0fea5b4c3ed07492d863a1905696bb04fc0da4131878a04c25acc14f0a8607825a9c5e31c2e2d362f1903696930d9c1fe4b4582460f140ef4b3f878a0ffa59ec3c303f6092c13d4b39811e4212307c60f0c2215e2595c3df1f492c9e1f09032955f14d45574b238382424a58dc3ad1c6d2c5e1f0900e895f14ec257477b80ba1dea289c5a10a252c56234905c962715147e94b1187623f2a3e2c01d0f892b3e1da8ace954f15145534a9d87ba2a723f6c3b90fd91eee29187ba961f00747664b0d809a3e7a585c3c91f6504c629a81309613163c1014273805609ca1a8c04706a12c1e1f487b683d7070c0f547cb877e076a2f7c5950f950c0e18185ee8ba7165c2e94b0580663d7a57bc3c120712bce29b906695d700cc7754adb87c6383c7058ada95cf0fa483c4adb8a8a2a9c0f08685027e12f256ac51b0aad2b3e2949096959315242738564958714a41fc8723212d2afe0ee908f01512af61ff81dd00f239ca557c8970b2a080c097c12f03bd2a9e1f186bc954b0ee429587111c2a07347f48e2295470f1c095867706312a762a08fc0953315147078e0b03c20c9c35e47eb8a521faa54ac6cf0a7a1552548c3c920092a36050903c950f05142ad4a838a76147c2aa4a7d86ba0ff2537c3c503b529ae03b80190e2d29962a1814703c1297e29f86cb0aae1e443cc86031c1e3b5405881e294b71b6c72d4a4f8aaa292e74d86bc895f131c2574a4582ba0fb41a44a3985460a9c03c8fe08fdb14ac0e747eb811a073a3e5c02b04ee08123bdc5c30856152c77081e88bdf03dc32a42758b2a09d410045d380623d32289c57d1e4511f65df8219177910fe6368c73043a2f02211c147029224b2208c1c5038e00f21cdc5630dc1042e025847c81ab015c008406980d21fb4084880080d3043c08587ea807b00ac008403b800a394a01bc6d11cd61aa2009caf7007a00dc52f839b112e009c02e803d006e0e6c44b802701aa297c02a8059073e14341ca8511007608f45c28acf152a004c3e582a71746130c5d4828d00d100ee01e803714be0e6c44b802700b200ea1cdc39b169a08dc583439b847a10fa01bc0371481004e2e9803d0736144452f85bd01aa1c6401d823d045e2e1454a8acf162200fc06e8595112e009c5418005002601dc757820306120c2c557865d01e63cac14286f2807700f406a8ac3168a2d3401d82370b4a2c1c2118595112e1dec0138a5314fa1c1c002801300ca144c0c18aa681ab035411f823d167d035606a8b4c807b00f42c486451e3100f62088a39112e009c0028f6b0b12080c01b8a410736144401e8b590472088c5b78b39061616dc32e85ee882300dc51c88971482009c02c80531e1a2b6c2088a9104462a32208c02700a60e5402c839f0542294c5228a990821291607888328bdf16242f7403d806e290401e8ac304462afc2db8a44807b110c522839b072a16dc1a9850d1472162444b8027000a080c01b8a4114960c2c7c085110b6a130c2828499149e0dbc7c58aa504462d14553803d1691293e0d983789497292c52d8b1a9497088c1138b3e948b28e444b8027000a) (ReplayFast.packedGroup 6 0x32e00380050195122e7a987f6890b122c24248fd8a3a147c28c88fc9ab725bc56788ee9a9300a47914d438e222b3a636c59318d930768db8932976f037406d8bb697f70eac1d483ad11852e4639681e084db14fc13681e0860b0c145c84bf792ba211483a88da97e72fec60e8bf7043e08dc5f94c1d97f608fc1148bf297ef2fdc1158d4297f72fec60e821b04662fca60ecd85043a30725fdcd5b1a92089c5fd51c5a362226c2638898a36b0e641c5831c99e346d4502494d80a60154870481b90362532144c28d051233c28e1c77f0aad46b62a78d6a929b46b44a682c31061206e166881aa38315d42b68678a1ff0eb487f90b2a37f21dc266893ea37b14fc1ea91bb8aae1cb40f151b9921e0b0c40b51b786ba24b2852c3df214946d626389fea36713fc080437f8a7e0f541bf4fa58632194427b8fa4a363132c2668a1c90370ad4160881aa35f0ea41d6882c9783002c5e051ad856e0ab441051ab8a6a2c2a8d4c00d000a04ea8d3cacf0e463e4a7f8c27f005e3fc2753c5331d4e1ad28a0c10f228245228d2c16104160d3a8d1cef51f62075a8d0c12503bd467e2cc867a962b14d458a519d8a6a07728cdc05302ed1f8e051812103ad0d0e1a187e2a17b012c85e80cca33330cc5ef80d918b9465e7bc82030b2a1aca885c007221531e60038005019931c60128072977f2efc28a4bbd977a08fc6384c6f98de31e411b8bbc8fc703ec3a8c65905c51b061ed8750865f0f7434686c10fc60cba0e8c3b103a1463682a8115231a41f20e8c52503a146561f2840a8f4f1e9c54e4e2b875a0d5c3dd87e59c561f42149c7e50525464e1b6840ca29b053c3ac4295877a0f9c14a412f8a6a0f24051812e9c2f023438687ea8d4b0f8470b42e787d6453212cc3af04b20bb417386a4a3233ee481586b2832f065c0f0518f83e2335217bc3a705ed46063669180a31b423c796518b875a1aa28c4ce51211e2afc7679088a2cb15b48b25187848a0ebc1c246ab87661aaa175c007001e04e216ad055211e04e2148c3cd1e91099639f838505d60992103c72f0e660e143a382d5040e0a428c2c3bf1e91460e1e583a4a3030b4c684517f8c4a33fa8bec5950bf545ee007800d019d0cc61ad8330a2f30ec408391411621450e1dc9142a2ef00a409951758cb611c417151738bee44e435942f585ae0bd28b8c3eb1c9545be83c8698a2db342463480dd17e145ae0078009014d41767078e0b20b945a63708fee8d83150436050a78756429a71ac2d706ae38d25a6c3b31699459e8a48e430f752de61778b78a2cb15bc30d51638042029a8b0c3e922bf0ef420542ab9c1e382c597903f01620aaa380c70107f90aae30182aaa2bb194434b515b8b6a15e287dc3ed21f53b9e1f48a5a9da738445ac42ef87720bba601c0291dcd1d661ee868d1da62a72352c7590fb61a92522d07d02ba300c522514f84f216548a7515984160a828abc2df074945561258e3922a709ec8a8c02b1611453e0128202a29b383c705873d0732417214ac24b1c821f84397905c85270a541c082929c5b162c2e685750cf531c61198c7085df1c4470a8e2d05de388a8a5c5b71d1545261d88525021e07328a3c3d107f139061dc852b0e223854720505d87c641728a2c0230265450e8738e4316992d661ed8b589ecb15b433d4e418fda3904354403380663d928a0c7250e960bca3a8c14f0a860cc43a881e09c6b0fd471a82f4a27f162c33d513d87ce101a89dc009001a01ca89cc27f04f644de0158f78a26b10d425d49eb805600a418a466d93d61a34514466987ce296a2b3c66d0ace19a2899c3a904c944c62de8612a25f02bc100512d854e0a8c02a8ec4a257002c00280a895330f7454c8720a25315141f181e0a24f0f1c33b85330d7144961f18a98965f0f8c59751238402009418a512182462da481e511f8aea173288ec3bb1d81446e2ff8d38a23308a46064e1385460a941288e12a22f180c05882a4a22b1d441964fd1a07e0f8c2a28fd084030c5427b82008d831a343604f098d423c22889c2971dbd43de87b82a482db05b40b38010a223443c02c82a086530f742a28aa70652078271bc69f1c6d443e15382a1221b16f410a4bdb97ce2f7410f8bdaa217001406750bd800e01ca7d7d0bd15e5281e51986c9140d3e4e1d483fa96d313dc7c983148e7b15141f18e0f1c163eba27bc3150b320c6223fc6850985115e3aa878308ae13dc23f473185b22da20cbc7310e3e065a09ac023026913e6134873d0e8a13e43ad845aa2130f5c1fd51079fc209a2103c207069544161eb86c907f505d60298174a207012c03951019462281a87fce2b07f543f61f48e1ca1f7152c0b881eca1f316fc34b50f78b821a5a867cfe104c535e61f48e3c980f08d46bc4c03a19e0d325f9cc0317e608d460350f589fa125a86fc50f0a06125a864c727011609143a182629a1f43245f08ce90456343a85ec30d20a93fee39183f88c670afc1f086070c651c3638680e69aa7149486f4c11a1a6008485e4bf597ea354c7fd8c1097eb2fd411582371a8143ce29283ab21bf04240e650158096013c1504c0182c2405213bc3c3062609dc0ef42fd87860bf486f4bf597ea087c60050f1883a3e2c0168278a1770f0c0fc90baa1df0fa420450ed8db617dc32550c78b66431c34b50eb811a072a874c5090136)) (q (ReplayFast.packedGroup 6 0x16662cc86788b7b005c2228a508b572d8c11d8b4289a71a74370439b804a2ddc2c085ad0a06143c2078495173217243d887af1cc63acc5878351155a2b3418492288037006c00b839b17262e945a780170d42134c8988b3089a7005c111844514c10e6e00d839b172e1114533823d16a90e6e35086130b7a0e6c112822b149a11145a5439b965a1114524823d1639014e350869d22f9006e029839b0036189c5af401b802e006c2b680530736134c2d5919f0d7611145b945ab8b5a005c91285c90d7611143d88b731cc6144c5da8b83161e2ada289c02f1efd0e6e02986850c06005c20f801b0b8a15b42d6850b0a1e0e6c5bb84b90b02144c2d58b950c3e17243d887af1cc63acc1a88acd00b20cec31b8aad161e467c5cc45ab8d421a742fd4513803615b4350869d0bf60e6c0298b770b0216b45ca85cf0a261ebc2d58b990d03193437645ab8736014c5ca85130f5e3acc2d58a9316ee006c2b6869f071e140c34e839d1f1a437c340845515022da403c80eb07fe3f1a029c01717260e6c35d8baa80371a8434f857914ba005c2ca801b00a6187c310839b1755014e00b8ba10c4a0e6c5d8401b802e29742cc85950af616b41c7850316762e845be8baf0b921ec43d78e631d662c3c1a885ab15662b4c54b802f034603d4029801100f22a1400d841908ea0774057439b8d3a0e6a59dc5990af6297400b869d16761aec1cd8baa9677173c2d685c90f5e3acc376864d0d0e10942228a6894bb16b400b8b9316ee160492085950b322e545cc861f0b9e193471d44d38d762e7a00bc44314ba163c59d8679248a005c5bb8b9909a62ab47c0823916cd134e58787691d660d449218acc802f110c59d8a5d0b1e19e492284a31e061dcc3bb8e630f1e08e400b8f0709a62d8c7c08aa8802f297459d84430d0a163c33c924504723c0c3b98e6316fe2db400b8f8108f22ad200bc017247e48f2922c50f0a061254285841f0d0a12e45a18b4b248e2d5a921c22304722cb47828b669677163c350869f2486163c52e8b5b16764906350869f0af12cee2db8223167548f62878503092a142c20f84b9175e2df45ca92471a6d19e634f869d1f1a19e252ec44714b929b61d0838f247929762c7841f0a16140c2878a552482491453485cd088616cc24a8a5d097229b4923c47709462872922c58f0d3e1a747c684430cf3437c33c52418b1e1a8434f863f0c92299c9208a6d248716cc2bc52418d7629c291fc6a10d3a19142fd523d81de09fa91dcb312473088c5a7515b8b1e456a8ccc6a10d3e466291bc5e1153548d634f85c10d293e0e0178f82a1f31a7c87c52338b023a328cfc69f0d3a0c2c8cf515b8d421a7c8ad5231832a2bc2917c3970d3a1014371522d89761a625afc62516bd48ae4f6835f141148a60cf8edaa44f15b434a45a78b4a169c59452258b0215fc5bf509587824252908c52d2421488e28a800b089d48863678fd8a43f178c01b521d8bce17ac4345137877e075a347c4a30b5a1a3a180c3011f35334e5ed82370456334a861c6070f21388e1ea853f1c3104f63af87630e2238543bf813d1c4533a62a483e903d1326e1bd834c802f005c2c2841898430c2c89b4bd1993630840c98bd0993706540c78c9a97ff430c113821b17fd335e66b8ce9043a2f827bdcf7b1be1470e8e18fd89d3714fc36585571d362a9a90dc3bf233948667f6846909fa125290bc5471fd9292e29e8a4aa42b072c909ce5f0aa5484624a85070ac9417e1e086b29e4b146429d905f1e4a154a907c14507b609b284ac6dd0d69386e29684d91c351f0e84a85fb0d421f0a906d0e51e160782905c2c91f25438e1b790e29fc70b641b58fe2a4130ef46b45207875a0b242f290091f25481628f880c8fd309143f48b1698df0ec40e64bbd977a31ba901c3e1149d43ae29490ea94631b3c51851db8756476a81bc119206d2b262968ac8a123162c78a5025876242421cfc39f0026177c1c6827e94bf0f8c52f4ffb875e40927fac3c91fe900de28e8036931b0f744c64c0587563fea5fccbf918093a7629e8e9d0aa9480643f84cb130547fe1db86a6a3fb0ed40e751fb870e0d328edc3b523b547e654e8926a3ef002c00280ac9ff73fec0e74f6f822e3dba8fac0b72149390e721901ca3e70f5453251f1a03a2082802c0b720090fc61f883a4a3df0b640bf40a58016001405251ed9722155a8ccc5c30af130ae29f906e97771e6c2ab4bb7a3322edc5dd80df185547ae1a384b8a3d314f470c51e7875638628f2c3b50399478e1e386b8a387470c3f34a4b9496155a8f0c00f001202a27e9c3c304f63f4c13f51df8a6e1ae28eec22b163943461eb879094a3294486851db877225c216dc00905b6047c1004fc7814e07e47e389eaa3b32f7c67f822b19cd1cc60e1873095870ed45614b6b8bee449a528ca51047208f45b551d79f3e0ffa8eac08723a70eac0e751b9a0ea2292791d1b9059a3c8a882c3ad22093dbe2388f6e957f14dc7288079157d280628e8519140135463468a049a8f0eac1d488c0981f24fc2638944949f14f45274c059aa235dc10e8c0e97f3351c602821917f1351e11782231a8d47465fd909c9daf3b5c25c51cf827e09b28e6c3df04d9472e4088acf0ff5472604688a0a38f243c56788a4a36f16547ce4f6f85b63dba7a9c3d507f53c8e40882c12371) (ReplayFast.packedGroup 6 0x31cc8f94a1f8776287a568c3dd0f211e863d090248ddb13343764acd858607c46204a618a7a29822d5c0c50b552b2e1ea920a958f0d547be4ac587a60fea560c01704f52ade1c58ec0956b0ed412f81ce9567005c1d0838f04f52ac61ea83ab1c652ab60c78c8295570eb42784aa98a3e298254bd1f31c224272549c51f0756388a547c51d075a388a540c2d9040129ee36a90b294db0b047c94a6988ba0fe2533cd430f35298e1e586b694c3154c72f90248e5b1cb42a9440986d2102252ec0171ecd1ace1e585f70d6529661e58fdc8f0f45243c3848294ab1b8469c4a518a66293636d85f7208d29261258336947f1b6c3b34a3b879a077a50fc3691eb11ece1dd87b286330f1c18c49a39aae352c1118bfc8f9b0dbc20647c580e206ea3dfc72303991ece16c836906311ec61d690b68f5f2b3c3d0ce5f0ab11de61f08e9c8ee704fc34284be8ed3432c66b473b8f3638543dd46ed82124852347c54709711a061a38ca48b3316646d146798a8e12ea335c3e91f21199e1c984048b930f9c75c45c58a9214c42b245bd87de41e22d7c4fd07fd0c4e189827c8b5b14fc1ed91ec8b570fbc70e45a79c862b3a2d2c3ef03d1168e1dd859f85b20da4552459b87ae0fe22cccda7095a32ea19bc3371e6115f607790d28af715b42b985fc8ad318fc75b44cf88d243d47f644c199b633f41178be4893b0efc7e2447b8cee3f8a21cc3b70bca1474354439b9fae45ba1a3c3471946129c6914347894a128c655430b9a4e33f411d8d0c82a7103420283c10dc1014e2979094802f005c01980530616054a029c01700a60d1c2cd85130a06143c24c8f8a868f005c0a9c43b087a2942029c439002d006e6a48100802f005c029801b02a60e6c5c34153a2b6111c52c401b80a6006c00b86a10d3e054c5ba8b870b0a163c1a38f81233e2aac5c68b0f0ed215e42cf85b10b662e2c5c785cf0d010d1e00b8b65068e163c92043478b6e089c594415380a6456c5a7806114a2088c1a38b3080a7006c0a980530c5a11ec21a8a4c88f7006c23d805281db01344d140538b8e005c0298aed086a2942029c053086a29341a380ec80a7006c2be801714b2014c73187b10b92168c2d38f37171d054e00b8153093911ee00b862d168d054e0a98347047a47720a9c06102a50d1e285850f0b86398402e8f1d067a10ac21884bc82a7171c5284053802e2dd4281850f081e2e345878aab02a6111424a401b802e0d1c5ba8b890b2a2d1c23d8b8709822964012820305ca014c5c5862704762d942078309171a006c55544c188f62e1c24ec23d168d014e31d805288f7165491f4347a2b60d1c5d0859523322d3c5988223073710d45304347873646642ca8435068d0e6e57280ed844a2b8200dc581161e19ac73185691e9d005e00d84c5002e107c0768448868f298c11e8b5081db006c2628599002e2bd400d84c50a1e140c24a802507420e5c2d2922501da2dfc1a38f1f15ae0e6c267849c873703b42d643478ee6398c3e28ab50b5a054e2898309073616545368fb081db006c262850f0a06125420f850b02a603b409f84a50976130400d85a5068e2c8459284770b5d03b60a980ed068e2c8411d8b1c868f08a41128b4081db03b45608225158903b601283a1072e3d7423180ed01de0a84069857b14f62a3c58e80431669054e00d92250b4a13142878503092a054c1a38f1f0eee1cec2d5847708f62e04554864d0d1e0c8419390bf16c615b428945ab894a142c20f84c50a1e12e450e43478a16107c00d84c50a1e140c24a922502a612e401283a1072e0d1c2678ad909461302267c04f1eba0cec076910f1751130634e8a2f143a198c23b847b139e0c245544347803613142878503092a48940a984c104760d1a260c50b083e131428784b916e2491c5b14347a48a2d6a0a9c5a500363cdc1a381531e3e133a0a9c5c1217e0c84287841f0a16006c262834709763cdc34285a50d3a1dcc3bb87791cc60c7c3c787b30b9216f402385ab08ee130400081528b7b0d1c79b84cf958e08ec5624153894a133c50f81530a3a3a6a2d7c18d093d006e00d85bc8b5b2db411d8b56893b2cdc1128b568037006c57f849d002e16b42d78b31088a48e453045af8af62b842d6c69f0b820cf434b457b844a2b9224ec01b083e1a7c285850f16ee2e6c8cf8b99093a2ab4289856d0d2a3b2c34b449d883e1a7c287850b0f422cb4212c5af161d0e6e012830903520d4689d81388037005c20f801b0c3a16f41a88b93073611221a8c5bd003618742d68017233e111433c842514c229a42c085c90f621ebc7318eb3161e0d4451d8a3f0a2606b47c184750b89109600d85bd0cf2117c2d68017084a144c0d6857b093a199c3d887af1cc63acc746835108ea3e0c55d449d8a2615ec0d68685083e142c287849d09862b441a887731cc63d1c746449d8a2615b438c923a884b006c2de8679233e117c2d680170a06143c24e86ed174e2ac458787691d660d442128ad10942069c27646ed807e16b42c086670f5e3acc3e64679a33e005c5bd92250b5a18742e487af1d660d4456581a7088a295421284a108be140c2878679093a13b233cc5130ada1c641158b248ccf18742e445c58ada165438c85c514d208ac59b45c58b0219342e487b11cc61efc9198667246e298a2dec0170b7a2e4c5b3823b1695)))) (q (q (q (ReplayFast.packedGroup 6 0x33cc7ee8d1b007e3e042078c8d084a34f201fcd13003a33cc1108d0680733f1c00ecd07003a338c2238fa2803b00742238bef15fa341c06f80dd1876319c0158055174100767f1844717de3f7468d86d1191a0074683803f18ce00e42c2876f0e0e01922c2c44717de16147838d368b0b111c5f786d1191a3f7468d85851f2a110c696403f9fc6111c5f78fdd1a361b44646801d15fa01542198d23007e01943828e63161e34f452b8d37045e11546718c3b00562e8252bc58b0b6e295a7f1c44717de1b44646818f0306344c7828caa8da31b447c08ce31fc6111c5f74f079fba346c3228443212234b47838d3c8da31b447fa8bee8da32bf43688ce31a2608b4683500599c608c46834ff59a2608e46834fe3845e341a7efc23d1a0d3e467c88ce29fbb341c21e8bef087608f46994fc799e6088c6834fa3845e2fba7c8c2191a0d3e0e1e691de9eff0db434c4baf83ce079427e8bae9efb0024002817a96ff0fac12582a104161a741e58b7f201a07148ab4b7f87961a741f5824b073e3a545bf4f6d875613c264bc3ab0eba1d7c70787110ab6061c0e64c1b992e060c60d4e35874e38d27b4ca8d1fe93a0e26e8e82952f0e9c54b4b898a4a2e2259ec1c316792cae29f8b2a9743005c7b44b418d962d02076c02301d92e2e26c8ba0963314b45c5447b878e11ea368c0171ed910e600b8b1884cb1b4421c4261875e099212cc26104b13dee2c78f149c6b0f4471a4f71878a475a17ec01705f90c1600b83049ecf0b9c3ae4f5f88da125a534ca690aa93d6634e9182966b0f2459a4f4f965e0a3481f4c5b85ae4532144c28918b53d1e2948c049a6318c46984617857a185c82042f786ae0b5c17b4c5d8a7a41ba15fc0b7057e181c63b4c5b98b6318c1458c5c9e7f02346bf4f318a7a2d0a78fc3ab1ef53b8e1eb8ee29e070ec43f54ee38d9e47a26fbcdf721453b2e1f583529aff334c05b8fa29aeb069c1bc4d57875614a40e64d418d8e2a723c3c3b90daa0d741fc425f8da6481a12ec4670f0d096e12d8c3704be09746184a7b8a3a29ea65ec2af07e929ae5979117207d28ee2a384bc8657133453543278a6e28ea192ccbd064e0c9465c432786560c9c6ba4cbd9b3e0c9c65e4cef855a07c46ab4cdd855a08240f88d4099a714fc802429d853a3efa60bc5551cbe47f22ccc3470b3130266238bb9043a31024d1c9a3181235fc10e8c16981308bc10c8c0897b7334c5ed8cef043a337275cc13f0eb132be2518d248d831a3436043318d1a0cc2246c48d195e358a53bc38514ed097612e8c329d6703645f84d0185561d7266fc18d17c9096e12f8cdf04b6340212fc26104be3352198c2d706613a3604d80a300213a0e33b8f708f47487441485e310591c4e15387a30541039607287130aad39be79682a69ca741743cc4ac1802e0e8456082791c8718e451c40a7801600140534e3b87d24112544ca8903c138ce1e982af234d368e1ea82bb1ebe40126c2c3ef0f6d360628d8e229a97051c265826c9a930fbc06281e49a8703d41ff4cdb8a360f5436a85eb18d9335e1f78c068fa30abc3e84c73877e14c47d48c7307fd32ee70e90dd1579328e29d8a6a990f132c5414c838a3e2a52639cce9176a2c1a636c3ad20120fea615c3ab0116419c8fe46ff8dfe1eea5f3c6cf16a12e563678be696ff092c73782a11c722dfc13c47bf87561efc2cd41eb8a9207aa5c3c6c9170d2b76707855a8bf7005c5728ac115ba17ec5ca4c078a921edc70f81e897fb0f1c35a4be787ae293a3c3c525021e1e1a193c32706463602192ccbd064a32d25eec06f00d600425dac0790052387a5d8ce1d175f0e1c0ee4ba7858e394c8354ba58a5e15241e683ff1f52423c3db81e900f2387a535c5190aa91fb68728a6b0fd92e862a38f38972314fc5c88552973f00b4636841d0b2e1ae22eac5d500fa113a354c51d0a7a1aa25cdc357228d2e66285850f21f248b25cbc69f0a061a74287867b0c02165c24b49d58c023b8c24b495793aa17ac2f1895693ab256c2f389d48bf71a8434e85890bf52e561188af49727005c56e4b8f934a181c5094b8d8756147c61581ce952f0d8c54b4b8b88d2136424a4b898212072a5c3cb851c221a924f5c2d31c3125361f5824b05b21ca47ff81c7073e27ac008894d22b12e0e0f882668f9302743e44b8199422f840c18c8696ff16543d144118822009a38dc0090e352df68ec8b7d17ce088c6774b7d847a08945ee4b7b86c20b041fe4b7786d63dda5bac35505cd2dce16683fc96e312b468e4b6d874e40425b4c2c71f252d9e1f6815d06d63df25b2c0c520f92d8e3b287b095570f5c29e851d15552d7e3b38b6b0dd12d6e28f8a9508ba166a5abcf3f0f352d5606283ef1cdd2d461d38b508ee7383c705855b0ee648825a8c36307f12d3e1d68ef286ff0dfc779828d1d392d2e2a585aa8b370eac2cd4b478a9e1ba2144c0b105112d0e15f83e11fbd2cee3658b3a965b0f945964b418a7a2c5a59dc3e121852cde1f38e4a85130a2486a4b35814209e2598c53d0aad2cb61b48f7c94cb1334836470b87c6299210fc70b043e08b411882191b09087e10f821b180d2ca606682a48fd30f843f44b25a0ba3a0a590c1af034a12fa58ec6c31fa91aa637f86a895830e845604aed802e09e210fcd75043e366a56cc36d1c7d2b5e36790d095a7) (ReplayFast.packedGroup 6 0xa4e10482b90c0e0a4c5a04a298a7e1c0c669430386063e6c7c180398ae200e237dce471f351a2620683e51f5e0dda332c00d000a04e21a8c02306a115ae3658a2a8653003c07b8f86863f471451442f3841a3b2a0d1c1a31d4507d61f78ba483e72bcc7c18639197d04461d383d707f61d747058aa71c1e44a43af8749022219940fa8e348223382c81f85a90d12052c0f9856b02221bea0f9c3af1c1640fc2d48e0f0d124494194814b05e605460f981f50ded000e0a8831f000547662478d2e82f701640bd51d78bf217c42bc445d88ba30ea8dbcfcd13cd415e82b81e2a1d31bf42324ce3a1ce397c671403f87de092c1e487e3007e3f1c7968f3321d2387201fc155022a00fa8d9c3b1039d467e026817e926f24dc5c78c76a233145432d8472a1ff0e1c7e54e6f9cde273a7ecc3ad0a3a3b8a3f1c3c90fc53cc636385e31e6139be3318a1c8dfb092c32086471d9a09ec2b682028def1bdc37e4d3b8a3a155c72e901c926f39bc49b4c6d9e1641fa352c23f223117a66698e0f0d49178609080a3226d149e2a283d51a76149c1d68c6d21fe0fec2f485e10eba382c7ec903f0b5219343d44e958d3e3a528cec02f040546661f5905c99af14c466b517d86be27a2718ce3102ed3c4e1f383bd04963c4c71f40e180c60382470cea911c142ee21d84949fff062c6564e6f816e2692064c24b07920fbc0e185f51c6e42ec30782a71cde0324063917d1ffd462628d9183858e2ffa8bec5031ee105ee7ff872902f545be1eb8c2aa06b0efc29a811d025e0ffc5878f2d206a17228adc60315a1455e59d89b2a28f0ecc90f51318a3e240a24fc3ad093d2e365c68a9301b646f288bd1a30586463a87cd1c509da33f287ac5a713054356720879a9313381c4c44b13a0ba1a963cc8c3a840f0f8c0df86a5016e09145898685040d434e3638a2e948b0b6452250cba086083c02c8e26a1870fbc6c281e902aa3cb201ed013007942de29b8a4c9c0713b46974b1787ae0af47018b16a1670af41e98e189f73188c56b427583fa3ee413a4b1f8c1e44b255ac24b07d61ca47068e3715660834809452b8a561c843e78ab5163d42563cc8ad49e8f1b7c24e4897912e4412533ca6715a92a6629483e31e8e2a648e950918726296a753c3c11d4d41de1b4911ca0db0eac0a7854315111976237865c83db152c0b781ec9ecf3d9c90550678b66413680885cca0831f2472850118b1616247c1500983b60e1c83c4ed1805a3b427eec1db20ca0e241c3809d012e3f72802c0790366425c01080109feb048c7b7903d0f92058c03381b28dff1bfc83d8121022a0a0a787c54b08d214d40e081e71c3a2ec40b783971e1d3f9e1e48fe68dff057c83c907b0dfe0e441c380c107fe46cc3e44fe389ba1b946974bb58a9619ac1f48e5120aa2ed40f447e5a03a0abc3f247ab88e205a408d87aa9fbf055c0b087c89fbb40dc1418f3303c92ebe5d7828381820a0a7e4d07d1f2a0a0a7e3c3ef1e5a07927d1cf9507da14d40f28e1d02ce14243e48c6b1f213e5606090769f2339cc78d4f4f877e0fa465d45d3879a14dc5cf83270062174c20e85931f051bce1f486f31d553cf636783f89e2314bc36e8564881f151c2074f07894e2a9a66bc3c91bfe026c1ff80a319ad3bb629786d90ac9372e1908dca9dc31a6400e4eb385a6429a6e5c6990d1a00726c6c6df22bd360e27285649abf177c7c14d3d875a427269dc2d30a4e178c6364d3380e206ca696c5e3163d348e0318365033934861dd8ebe934f269c05b8938940f281c3678a070d8e282a68dc65f23fd29de1eb8245075229da611cdcb1846089c6c6403d84960e2416f827b007a38e2689ce0f1c163d3a18cc2d90631341e61d8cf39cbe3c0a671c5270d8e2cc265fc3cd0a6e4622655c3c9014238e21adccab06b60d7c4e24cab91120d5c4484c8d8a5e1ae2635c7c91e7a0212510c1150f9127464e88a210cc628ca633c15d20fa06c405e80c11ce1127e36a849e9877146c5984abf879a2afa60cc5df0d86407a5ffc3a91dc52fbe60c82271b052e8625384a3197d2c3e00881330272026c8ce4aff805e2c2257ec3c903b92a3e16b8fc894af34842518d2a912f1d8c3bf86cd0a7a14742ab476f818a0a92383ccbf1986128c66047059e221ad237fc1d703b20e1c379c4fd03d111f623e8223045e31aa368c3a71dc517f67548e111bdd16be24c841c8b432ffc6c38d5f043a307a2c2c3b7203a17ac776457d8daa2a3a24fc53f1b45115628e86fe884b147436a8c6c881f11a426c84bc85fb0fbc7ac429998d23acc61e4275960a00bc24d426f9cc247aa109c1f91dc101de00882511d863dcc1094043808201dc379403f8b5e07a200ec01d007e2fba00ec01d1fbe34ca01fc01d1a6640142078d37007e33cc02782991a7600746998afd15fe225c2ca8025236e341c61d820314ba09d4137823b0b86344c69182fd066e010c5d4829b18cd0a66683801d1a662bf457f823d044a08c411d8bef19e6338c689802504ea0a62207c01d1a663f7468d8d07047a0894118823b17de33cc6718d13081e115461d440f881e34f40278afd15fe09cc14c8d3b084a10d46914425803a34cc2d08fdd1a3611142be8d2d0302069423b849f1955019616f904c807f007469982251a0d00e62bb85fc803b00746798f9100722fbc21b8d23003a)) (q (ReplayFast.packedGroup 6 0x3d2c89684db05c615c4723863d840618e413d45c9877a40ec12583e7221e00148744305819e07ec1f3824b077a153c26783051c7e420c70391bb0b9231e475d8ac11e960cdc8968ec50c7a40545be45c99daa172419984da860b033c0fd84cf07ce092c1de854f1c7e19ac2328a53060a38dc2fa8b1f1d1119ae0fd80cf049619ac8dd8a530192191c7e94a5386ee38fa308c0091f5d136e1f3824b1eb2136c30886e089b70f9c12583bd1e120e9430986391565133e0098a5305c3177c599403d85c2083401e41fb8d86033c1de81fb15ce138c8dd86470c9235a47948eb116fa018421a92071ec6021c28d8dfd0f3e1c3c90a80e683f7033c1de91bb0c8e2acc0fd80d122f6442c0e1854b07d248747e78ba3080907ee8dd8649019e1b0c1de866b03f60f94703840509b629e4795833b097e131426744dba4722df47588c0d087a10d40128f791eba146c90c90c483f7033c33581fb1e52136c91b44cf8a3648920fdc6c3019e46ec33586490c8e48e45be8eb1087a10d477d802518e212fc8ff81fb181a146c86284cf0262144c0538f62a4770c1413c5239888a110c5be52378a36193491251bf85a20adc4db50c5a37e28a486252338a3e1bb2916c4270b6612fa914c39902023b0a912c93b0e5a26a2910c4ff09fa12ea834c08120d148761f48ae721060ddc2025215856e26a2903c02506de2c848ffc2031c9315c4724416b82d626a28bac36f22a105ae514893a80cb05ac03251539676262a6e3cc651a0a03745f649d593aa12626d2c4bf08de1f724d5c0b7135507b6007800922f607b26bbd15304fd308e6cc8da5045235da606cd2719da089467e4751874a45d43a884bc8d4b308c3528c1f0456361a5e8cbd1183e30346e34f4b84960ef47f98e589d0f15b47a545118a2245d264cc1c51d0d30360c88c988e5b14fc3968cd284430884606459584fe165413c447f88d211fa8bac50f22ea0e928f6c0111d1a0212067c0cf13f547ae72789c4a273092c89c51e9816e24ea8efc54f140d393e78188e68d57393c35540cf8d9e033a8eec6cb1411033e06789fa9d0714cc74140cf819e21628ddc54f08c9084e1098278819f033c8dd91c38f3630ea771c2d31dc546ee38890a2a20b14644794ac585762b12067c0cf11ed2e3628f8b8c98bf2e3447b48f18a3a147c4784c358a3e1464474483f8a7a470a17ec24b05f920ee8a4880c8837106c2244809a2ce21aa402c805229220ea3facc3518bd01a603488090fea041c41f4c3581b230d286ec3c900223a3409081dea1b714fc8dd45f18be23e167c28f82a1a3176482dc081089d0d6e82d835b13b537f66fe8556a18b221426689aea1270b4c15d89b6a0b70d6c4468363137d3ede4e28a0b0cc627fa7d7c2e30aea08527bac3d70f321e9489287651e793cbe27f8f7499eb2174435866310812f9e5f88d35045633d2067c0cf10b110762b685b3083a11225d2c85d099a1fda42fc51d0a32217a5cdc3d717cd1a963528c229663005c862498d87ae0f844c64b239b8e33140c58c1e95fb00cc7bc849494fb1f9c3bf8c3a94cb1404042488780460c9a3d8c00f08e23eda3c5c09b02b11dce1668a7c8aef0e9c5cd415982c60562097c5f71c71033e2a7869b019e04bc4fd85770a3604c40e08c3b0f32383c669864d112a26a4907872913c1193650784cd112915de1f18c3b0f4a1d942bb458385be3d622bbc9c916a22252097c51b0fc604bc82a81151ca2026c00880cf13f630ec3cc84e30a7e10a43b9412f819e27ec250812f143511fe1e484ff08e22bf41ff80a3027104be29f90d10aae1e643cd87a51c2a1d947058aa714f6462c69e864d0b0644943c540cf927611fc06790830a960f240e084690a6a04c408e812f174a32ec59183ff161e387c1cb80570a2a130c0b4c44f0aee15cc34b40cf93f6420c2a5847f02d2033c86d8faf0f62225450d8e51010e026c0b781e70162283c1668a648f63221c1d6851d07ae14f470c855705761e943b287b11329221e1d6851d07ae14f47978e18819f420c2a58887019e275a443c3750a9e1a8c3728d1511120d7c4df416993f6420c23f854f05ca0dd44438b31211e3ebc0b44e3595e63e0c2fb86e896630b941ba86e51a2a0d8c1ab888e910f0b9435186e50c02345469f83631c69220e222806317e1033e82a8e51211e0b54332809b1f5e033a0b4c2e50a96220c82a8e5105aa199404d80cf82d2033a441c51b110e0e9c1eb8b311dc61e9415d876516a2220a443c3a707ae2cc4771879b0f4a0aec70a87650f762d444434fcf872643747614faf8a960fbc70e81e902d23cb2067c0cf03cd11fe2a7847f0c3a11925c2c4e3212511fe3f183c908fe24cc4a383d70a362cc43c8879b0f4a180c3a48765170a24741258faf129614dc82a8e51055217dc35c8103022a28e4491865f07d60bdc4964faf859a44125c2c2bb170a3b8c4a583a70552248a23fc3c903b6420c83c803f079e11fc507851913f63ebc4e482a914353ebe29e85570f4a1d941d38e191e7a0aec1ab899488ff153c35186e50a3a41e41e787e320f6057c2a583c903b63ebc3d58e29024640f427f809b200a0044262805708fe293a7d7ca0f0d46180469f8663139105660ac80109f0f1b1c4354f0f8d8e252a765c4e300222f7482d4e358cc622625d2c12f1e1d17562ea85f91f9d) (ReplayFast.packedGroup 6 0x2fbc50786db1d4d348628d879b0e2232ee5888acf12b1308629f83e70496394c1958a0f14a2286a14ac6c700fe1a8c5f788f7052a24ea3adc51b0efe1d6c8134ba58d96251a483d0550d3a0efc0e083e51a42326416a47858d9624123bec6cb146913d636d83c10d6617dc13f8c2104f513ce36589b680ff26a428d807e811f2304046810924662e2427a84f30e4e1c943be8785011d116e2f38906811f116c24185df011d21a65678095220d20a6156918e8fa304fc90640e38d961b1c51a407f81c601fc3a9c6cb143105ae1df80a1166a3fc489b40e381c601fc36386c302d61f422acc2ad1c4905ae3448a1a828b0f0434e854b07d2070c2348a3f0a661adc35a85150bda113c040808321f63e3a071c8950fa201fc363814501c624ea0a2cee71435038e1f0807f0a7a1b1c36187d1143623dc071864d1552051450f89c881c70f0451f8a510a6627244bc86b7204a0ec404a85df0e4e1d0c830408f8cbe417a03fc16b00fe038c2ac808f1376146c3a9455981c601fc76180cf02d61f442ac883881c701fc76180cf12a101fe3e8816b1d8601fc071482190fe13344be4559a03a34ec3ec85390a7e1dfc2ac8ba510323d3c7ac40e3819e146c29e8b3b0aae1e6c70a882914523ca42a588210a36155c3cf870f0562023c071482990d24074414407f80fe26a2127c5590f361c44127495b903e418c42649119222230c683895a92231c4487388c0851723046718986849f2b3c831880e83db023c8e4407f9d8605ac3e88f3d00fe07b4127854b1e9e1932127c0cf122221620f6c3bf019e07b41f4854b21fa07a48418e5b051613fc12741ed819e3d7203fc4c51e7a3b0c067816b1eba152c3e890fd22160fa40f683bf0382033c65d8fcb1bea396c89b807f0a0604e417f8f969ebb244429e8f5c9223146c514891120a224f27aec82320c6216a7acc82b10d6169c4064f3d9d86033c0b58bee851734bc6768cfd0c820a2a794c949203a244a453c94b10eb407448a47a19242229c3d088748bb7176c2274f09a3ee03c248bc5e30bce245a145c28b1a5531464888a7f959e229a071c0e3016243f2344c6891cc905ae3e88ec314fe2ed428d816b10b129fe7618f09019e146c29e85570f361c44794851b0a7a155c3cd8711019e02ac53f8e8f12f20ac46284a7f900e2b3c41148b394fe023404788b294ff29fc3ff4e8f811a3a3a761c4631d853ca64648acf129d176e2ed83a49e4b181c4d44f098fa21b6c761c51b14322cec4d44bff97fe26ba5abc18516ad361e76191ec8c230014308483f8d9e20fa64bc3d71e792c5e3668b168c2f1b3430b4b3187b641b223ec51f192d10fe23e843e8da71b4c6c34a7994f23ca2187c30f1661328e2638ca29a430f946904dcb8942372a198c3dd06612d6e3678b5a825f0f2c0974eff819e28521cfce3f04960f9c1cf83bd24752a261ea8a88827b0ee409e4ed789963c925d1cab317451e1e1e887868663052419846a98d8e1aa2555c6d5155525361e1894c9d13147c2a94e05879617dc35c4dfd87560dfa6f7c51d075a29a26d0c51f075629a23e8c7d117231b3c4fd4145972205144f04d878bc6462a5a4c2cf16911f464d4851b13f6225429e85570def1e943b28bb0882b033c3e84413882a104c37b43139c6a02841898326958f0ff456389589aa703cc02144258bc610924eecdef125925764ee901d12b931c629f851b0aae1e6c38887991c1e2e246a9809306fa436c0f0814100851d4e69d901d0bd613d47da4287850e1d4a60fc35f0b352ffe59d8a228ddb146c376429d848a0a725f7c9791436169c47b4bb1856a2d2242bc3d3055e3e4a410cb3b12ed1f9671989788fa3215469d88208f571e6c3888d5a8ddb0254376420587521f420b7c3ad0fc904b62a587ab025a027404b828302de079a096c54b0f5604b45d7816f0506081214ec3b5037a0b5c14e412d878a04b40eb483390ae181c4194a6597fe25e2102ce1d072629945d8402b840a00bc0158326910f0084443403d849600f231ec5710aea092c31e8ecc85c3213472088028027004c170839e9667417440c40cf819e2162110c2211b42361c1118c1e84432fbc11c822094f329e4795833b097d2c863658866963f146c59d47798c0e1de2127ce671dad07ee4198b3b10ad033e06781fb1fde093a2d8c69d203e14dc2d84ac18d962272530c6c7113d136e10890030b6e192a127c1fb019e0ef4127840d08160e4c1f484db01a246ec530836f22e60c12530c40d077a102c1f2839314c2111c876830494c30ddc5db83050bee1acc6108e0489b707ec06783bd08160fa426d4a53816e26a2335c6c7137518fe1f18b908c3747a44d445c9a45a17322d8c70523ad133e4848a6113ad093e0fd80cf077a133c2e485b10c2a186c127827f04f645d420645c9819e07ec267863f081a0ef47d385c9086a2c8231fc0cf03f6133c1de8fa70cd5133e267863f01a5133e0fd80cf077a465406985c90cd610d42678c110c76111413e84bf009a31c2267c1fb019e461485b8efb097e131428d84db1e1e133c44a466ba0062df2267c53f099d17263ee85b91dfd136e49d851b145226a2267c72d0aa61e647078ea9131d0c163638a1a807b082c01e8411074907ee0fd84cf019e2b6418244cf819e07ec267830520762b9c1f3824b077a153c2e48c791d76))) (q (q (ReplayFast.packedGroup 6 0x30ec3d2876523062e6c41f868507de05c41668ac68c9b0a2c45380cf0a3614f42ab87a50eca20ac1d4864c91430a2c45380cf116e2282145c28b10d3229c8dd428b8516019403f88b7114e21a45da851b019e0fbc4ed8ad10c0632fa434c0cf0a9621a429e89119a76286a434c82b12de146c29e85570f3a1c7c1f78f4f1f2e07a44108355027e018c0cd428b8516229c067807f0a3619a4434428b914e0a2a486c7fd16222072145c0cf0a7a146c2ab879b0e220a2c69d8acf12110a2e1458f5891db24447ac41dfa1a2077c22748b7a10601920a2c6db0d3a152c0e18533028a411c2f687b0914f01942a585ab00fd228628d88a10752146c29e85570f361e943888765159e325c1af88e2914314f42ab87a50eca230460f896290d331746ad48558a7a155c3d2898716c6258a1c0c3a9234e0e0443448118a9e45a23fdc66914c11b4e16383a91b01184e1618b8280cb22543098b9100c9184e309807f00ca1b0c7ea80e28ceb1b2c4c2461380fe19a41828064882b1c3c59c42778d8e261a0b5c9130bd62522032c16b00ca46ea130d1f110a905ae61d816b03820194067807f0f361e7c3d28e150e1e1d941308415114e14dc1e68e511d8e01ec40c854f0d3609dc49989dd058e245213bc65d167209dc487441580fe09843cd8e1500ca19a406788a684c30194309816b0a361054130465d87d63afa20ace51079a033c29b8ec700f61e64707853f1d5201fc20a865d019e27644bc82c714c9197672883cd0a6e3b1c03d9198882b383c29f8ea92332212a130c54f00ca184c37287991c1e14fc7548e0b02d601fc8948b2f207e2a9c09f80b10c061a1420a89e11be6098410583c521b245b220ac7a50eca01940678415235e19361b38c968c2705ac032807f0f32033c1f3905d04a2382c55386851c1e44a409f83bf11423b1a195c7fb012a20420b5cc3b00ca033c03f879b0e2205ac8e5832b238e428c457432b8cd229fc145416b8f4a1d943cc8e0f00ca033c055807f0a7e2fbc19583d503c6184c0b5864c8c27153c5fd86e507f630f406d8f58865701945f7879b0e22033c6ad416b8f32382c81f8603154e1a147079129027e2cbc0588df3041a0fac309905d06f6094c33a865d210e22848f1406580ca05ac5c84327a02e0c9a032c06512750a561eb920a84ef2e6c48641df84a60a8a05fc0bf01860042032c53f15aa077c14a80650a7e1e647078ea913da1e943b2816b06562b2c4b1879b1c2a14fc3cc8e0f1d5227b428d86d30f4a1d9403f854f0792092c0508b351c7227c429b88b704ee38d245bc3d516a214fc7078ea9137d0cae0b580650a7e1e647078ea913b5019614a816b0a7e2b54032807e807b005c01e406580ca1e620efc07f02d60a540ef853f0a36155c195853f0f32383c71248ad87d607041e4824b014232ac74a85950e250cae1ea853f038201943ae879916a20cac45b83c9156a22b44e548b787aa29b44bc48ad83820f241258cab156a2abc59a41df82d627ea032ce0b154e1a1481f86031c1e44a409f8b2f016229ac1f582e704164174844837b07163e7c03287c903be228627f84fd1e5e10c4261469393f234b44fe447d87561a4c23e909d0e42063456e46939be20eac23e819321390a560b58463052a1a0e2a78a3123b90a56231816b052a1a0c3498c510e221d7c45b88a51142228c45683d1241522de4998c1f12591a4e29f864d15a91a0e49d807f07d60a540b5854f08c6035c3748c2104c20b6434187670f4a1d943cd87110a9e1ba414286131a120d5434988b7213a0ea416788be916f22dc16288ec8d272b3c2cd8c7112d11a0e3cc85ff1a721a0c1aa873c8d071e943b2868308b6230c69e88b68d071e943b2879b1c2a1c448ed8acf213a25b46968970852b05ac23182950d06153c37483790d251a0e2a7851b0dd230841bc8d150f32383c5978683225202c4043818d01e21114697429580fe05ac2a7869b08c61ba458082948d27307468a46838f321e6c70791250e2244a40c281cb11c5193629f87991bea383c4778a8711c5184e1738798852b1ca4130c37b1a2a090e1b2868282d724ec03f829507ce3994361816b04c204c4121426187ce0ddc7cb42438c9a146c90789e082e739947f586e082d72c740df846300fe0f9c14a8f9706aa39943618e0702d605cc50d89070486184c26688211446272c1f18c210bce09843cd46139392090c72880870a3614fc2aa879b12f20ebc39f8a190bce0b14134417387ce0474105817301860a84152839904a60d4c3498612963b118c03f83e7052a39942a786a30dc105ae703824b02d51df60f88914823b0efc90d811d0f910a56690829500fe3a9c58e877c9beb1e643cd8e0f0e223aa46fa4b1d963a01fa761c6c3205d3a9e3348a1a9a43348449d4e538c064302690cd210a7e2fbc03f83e7162630843cc879b1c1e3aa446e8e0b154e1a147079129027e092c12183e3037e0b9c59683551ca509863a4873f04c1394e3a4873f120a230446c85e704c30b141308ffa9a4301fc29f83e70a3630843cc879b1c1e382c82e87111d5244a4553824b16222b3c09f868512a62cb44af4c218a7e2b525f7c8f7127601fc14a8c210a7e34847078bef1c4b3aa44f04df5959e257a690c721159e25e25f7c07f184214fc1f38e0f1c1641741738a6b04a60da41068d210656) (ReplayFast.packedGroup 6 0x209451f8677224e0c5c2eb8e8082e31e0c38884cb0a36119c0848b89211a05462298480828302b4295851b0a7a132c2aa87991c162a74070806502820544266852b01c2381c29e84cb0a3615543cd88ed02cf418c48441518a3614f426585550f32382c54e8ce320e205c44b241418a3615543cd871112b6093c48687fd0b4620b2070c52b02ce05040a888f70a7a132c28d85510f3e1c3c3cd87110f32382c04687eb06fa1afc3018ed5016203820a8c52b02ce14f4265851b0aa21e647058a9d02a227b459d899482a314ac0b381510282146c0b98905167623220b9c53d0996146c2a8879b0e2202348758d071712040c0b9915313a505ce1b483190cee2ffa0a0c53d0996146c2a887991c162a740fd88470a7a132c83b814082a314ac29e84cb0a3615443cc8e0b153a1e6c0b383bd02a205cc170824103322392120c53d0a3615443cc8e0b153a338c47141738a3605cc1208ce313de2cec4cb424193da2cec462417390922cec417415182ce2044295816702e60542072c5510f3a1c7c3cf873900c60adc691836501ca0bc4147824082e714f4265851b0aa205cc4668b3b146a3cc448241738f361c443cc8e0b0a7a1fac671837d0d7e28d430389ba82a314f4265851b0aa21e6c1de815120ee05cc405880f228e20020a8c53d0996146c2a8879b051a21ac2cf8150851b202c59d87fe83331e647058a9d19c627c20b9caa91c82210a0b3c52b0a7a132c28d85510f32382c54e80b907d2296c0b388e313e2338c425416781720fa452d852b1c0e132c28d815111ee338c2674151899614f40a0c80d1552210205cc065142a146c29e84cb0aaa1e647058a9d08fa24b403287a1142902b628d80650a7a02e405689f5099615443cc8e0b153a2762056c0b90a7a02b4231851b00ca1bb47ca89f913ea132c2a887990f36382c70a8b41133203146a488ad02ce4104434411d858a2e0a05cc0ad077e14f4231851b00ca02e408e814115aa2cec3cc879d1c161c7c0a884cb153a263c2d58d491d8213f409f835503323aaa0a8c51b16760efc4d285ab1a923b0427e8eab0c6e01643b7915b13bd050608e851b13da0f740a88a2a823b153c7ca826702e604740a041738a9e284c08ec4cb023a05cc2768d2f0dc2394482a8907012e09541388f9f1f09099e0628796817314f428d80b915aa1e647078e0b04ce11f420a426780ca251429e8ea913d1054626581438d1a293a05cc3bf0a7a01942a7817301722b543cc879b1c1e382c39f81431f8a381c3708e51010e054448a85e712461df4162826682a30efc7e2854f207e29ac106820b023a43e427691b10c46189c6948a471a4d050e28d8b3b028211f448e41418a36455a05cc54f02e60efc29e851b00ca02e47e28ec11c0e0d548d18f450dc2155482a87990f3a040c7078e0b0e3e06740308141128629ac260820b023a13b205cc51b00ca1a4c72880870172050623e8946817314f44a1898113623d140df83e3048a480c8e690a50aaa3a74342813f0282050c05c879b0c12182c1468b2d0e7e27341d7918704c6193c0a846938a7a146c2a785ff0d26132c23e85551cba3ca2349c981145a17ac52a417387ca05ca0bdc677201502b60bd891308c602b4265853b0a3615543cc8e0b153a276428d853b099615543cd8e150f32382c4fc8b411332239c34980c514ce2dfc4b340ad87d2132c29d851b00ca15543cc879d1c161c7c54e894913da25a40628d4912aa04fc7be8bc1015a03c4030819b11420d5455b49698a3614ec2aa87991c162d0454e898e9293252447b851b0a76132c2aa879b0e22070c5338b1112d216ac6a48e070a163c4c4ac49698a3614ec2aa87991c162d04703898a9293241428d853b099615543cd87111622381c4e9417b9226070c231851b00ca14f44a48a0311d6299c2ab8b3b12d61e6c4ce871107de03142d58d4904962c4428582a102f6270a4a4c91308c6019429e851b129228ac56a8b3b0f361c444d2895512ea2b3c47a495587d2092c45049498a7a146c5098b3b12022b543cd87110386146c5338b11131216ac6a48e070a163c4c4aa49138a56146c23e893a8f43132c28d847d1c0e1e82194c69d1ca2423c194809702da352245bcd5113b51e5e1f68e1d03ca13f43cb48a7884624b43468cca914303148888d488f2f3e547d181670f921e5c078802303b12156847885490d327f480e896690ab3b6c82a46ed940a146c37643299ca2025c82a83cd0a6e07041f68f950f9239cc7b883290bda3e12410cfeb23561b9470147fb93ea1bb623e89328c9b40744bc452b80ca2852266c8e51a7622d223ec3e31a95105654e892c87032a744f041718a3605c4643879b0e222b3c65d8d5b0b46261a0b8d0f5145d05163ae852b1f25023e1d5851f0a7e0f5423e855514d22d5c136407f858a463a032c86902e2019403f86cf112101fe03281710ff601fa032c1711722023c453806502e21b0c29e8381028a461428d864d101a23ec2668553082a1e7a326cacf0dda1c9c20a885c87031b0c8c286c71f0e242456784150e4d023e45380cf00ca05c436191850d8e0e040a2851b105625f4410808e8703033c4c3417182e22252145c5e705920e020b8c51b05162b5c30188a102e2229c067807f00ca0fbc65f41718c9a0a2c28d91830c9a0a2c28d807f00ca229c06788550a36)) (q (ReplayFast.packedGroup 6 0xf5c2cd8c0515121efc3ae809301e6383c02181e28baf420474b40b996ca02e22d1c9d11b71167e08b81270021162e29b8e292032160e80f8f9915e5141629983b1079631bc0e78103010e12643568e3889df137479c44cf8d1a2232266c1f9002113062f5901d16c21f5a254c2cd214d123e296849889030f0c55a447d871609447634453959e1c841eb8b751585102616b86c082370f1459f811b0f9207720b8ce0f0eba0d740b8437d9daa44b463c8f4a86cf02548678ace86cb0abc1ab82d714ed0d7e1af862922fd0d7e6988d0286671b747ea4331968613bc3194327897612fc23787dd21ed0c7e7348b7c862f0f2c2fc858b0d710c4e6e5888c8617092c1f5858285f71e0444842f18e46355a170cd53165d0a4607987ec851f3a346ff428d8db60a42135c3bb0811099e128801082e30ea41e98cbc811f05c4367808e82e3099c0b88683011d099e112808f0d864614032808f02e209ac133851b0ad619d43c2853b24262b3a133c267044b01940478171044a09ae265856a844b15ac1128ba4849f05240a3892682db3e547d180bd157a3e447398389013a1f240b68ffc82e305c44fd808f060a1b0c344417182e2023c5c8808f1dce0c120b8c08f02e22e420fdcf0b1ab505c6032808f03f60c14135806502e2023a0b9c1f1186105c626583050d86153c1278a3f143e13b40b984230d32229c665870b0d1a05c4397424f91ee0f04361851b19761c8439387251c1e1d3c3a1874b0e16245449183b5012a041c198892d07ca101c3be8355049d09ae50286c30a36260c4a28901159e025439087270e4a383c3a1874b217227a41f283b50782287c20389cf06aa07c4083824fa2f20bec1c1865f04d6177c82f42418d8e24220fdc065011e07ec12782410d86296429986b30cbe17dc80f826711de27fc0848ed684cf023c3619160849f1b0c8b08a048483023c361854f22c2281a0fdc1fb00ca285404786c314b214cc03291c51276089628d81470c7d07ee182808e833b0b24711419b859625ba0ccc3691ead05ee0a48147102905ce1dd81790e360b641b4912e8283094432e40b987de2282056c3c304962bb459e408f815a0504056852b0a36132c54a87a50eca0f5c5368979017202b428d806502e6066404784cb172a1a340bd8feb109505ee28d808f09962e5434688470a36132c5ca868d152a1e6c0bd87a50eca0f5c74e860308fa066c5a4892b16aa264a0cdc51b09962e543468a950f3605ec3cc8e0b07e62d040ce417b96d605c6471817113c9023e430819b1fd614f40bd853d0a3607ec56a8ad716761e6430182251c1e2d5404788e11155023e047859b06be24a2112c991183e232a0fdc9e7183e23fa0cdc3f30a9e2dac2fb917d063e2d6c1898900833305cc34e80b9015a146c032819b09962a543d28765033207ec0e087291fd62ec45a4883483f7146c0cd84cb152a1e6c3cc8e0b07e607ec5a084cb0d3a153c374876709da2e7439488cd02e226ba0fdc51b09962a543cd83f3033b153c37489050ece05c451141998a36132c54a87a50eca1a740cc81c10e523fac5d888368333146c2658a950f4a1d940cc8bb106ce2d6c466419b90c23fac28d819b08ba2d241b3859b11fd066e1f9854f16d617dc18f8a950f4a1d940cc83130a9e0c7c5d8836716b6232a0ccc69d0e52253428290ae82f71d8c3bf8ad482e702b40328a15099605cc435851b07ae14f41d6836714d105ce28d8a15099611f41f9854f1042146c54a87a50eca0f5c74e860302e60d9c1eb859b07f20eb44678b55116105ce28d86f7152902e605680b9028330ec3d2876506ce2dca064c08708a60c9a05cc0ad00ca02e406488410a36132c5ca868d08fa146c54a87a50eca1e6c38889bf124605044ac8cbb10ae2364133898a82830fcc2a7882111b21e045ad40c9939e02e628d853d074e0d8c1eb8a6909962852056c0c9017202b461d879f0e1e2ce44b740e5993204e2064c14100ca02e450a8c3b0f32382c54e80e50a7a153c0648e3513b6019428d87fb142a14dc52c85f70792132c28d80650a9e3944847905501363b44247816d1a322bbc6948cfd194a11443ba86490952349c1128d1d0ef633b2064c0b9015a153c3728065142a132c06440ad815a02e442940e581ca050603280ad01722854265854f0dd2032442940e580ca02b405c8a150a3614f4265854f0aaa1e7438f879b0e221a6c37681c310a6032437283cb23d62dac2768cfd0c92349c1858c0d01ca29241bc40e580c60adc11d819d118e04244cd40c9910634ba05cc0ad0a9e02e42328065142a0324265854f0db62bcc8ec905481c32a7442540c98192286c29e8d3b12f103260328a150996153c48980e108ca38fc7f7824b07d20efc0e080c9206a13b457883a50c822cdc19986110df90386489885900ca285428d853d099615543cc8e0b153a278450d8e0707d23e5c1aa851b0a7a285426585550f3a1c7c070898b00c6348c0cd8103027e1bca070c53d099615543cc8e0b07c21afc2aa879b1c2a27241d980e50d4d02e605681410a56038405c817311ee146c29e84cb0aaa1e647058a9d20e2258c265851b0a7a1554838879b02e21c4487581031a0e0f044ac897d06d205ea0b9c51b0a7a132c2aa87991c162a743cd880d0e220f0434e84cb0a7a2aa4567881d103e0da416c873102e2) (ReplayFast.packedGroup 6 0x191c35c49ff942a372c4f04965909a0b0c4b249f98a3e23ba4f7c1031291279e7088aca8237019408d88708397147c83981ca93bb240c5ac88e493a3398485f89cd8b8212fa4d8cebb23350c4e2658312934b2044687488d911a3a224cec7371d3d266e02c8e9884cf099c887499784a60a9a027c04f00e526266e588e48d4b1a947b585a092930ed428f81cc8b7739a42dd82a4924f14dc7748f828b770a847238e450b763d42456c2b71afd226e5568bd6905b1e64705841482e305c45ac4225844a264c41683bb115a249c44d836f1312252429e90d3080a28bc1c88901154a2eea493c6f3124d22b61128993105a226c37987cd0d8628bc4c188ad0b4e240244dc993124d08964d4801b105a264c11283bb1ad21a6400e8b1f236d08961f982251135264e416806506de26a400d893b0f9a1b0c7c4853f212a344c67b912513c1264659588c093170f8404c49399ede048c81e8097013a1f240ac806703611b1e36389f092531b1c51346358c6a0992479c60712711b563bc8938827b1b541d5853f07a6215c0a2875f027a383c38888a70ab520b650a89fb0d9e24a44fd89a911e60f7c29f88f7056a20b24bbc3df0a7e15543c48d130f3123ce032898911e6146c514806502463dbc42c8ff5207a13143e4897700ce058c1aa81b093132a3477f4981848a0ab481449778a7e0f7c4b9cdef14d225c61d4897a92db04ac26e90aa92d702dc42d479387be14fc3c982af12f125a629f85550f4a1d9442b83df1bfa22e24adc51f0a3222a24aacb5d0ab5252628e9130928701b400849418a3a14644a04929803624ea493c08f1135244e28e85191421243615e8976920f382c5a048f385520192476c3a91b45238628f83d50a7e0b3c8f347d18f8a01c408187d10371233e16c83c5024640f47ef86ec91930eb428e84c7118f0b0477948c58a3e0f5429f87990f36383c388855b03c637c48e9810d020a010a456ce3d07220dbc1dd9120914f078c148c041052207320a5c53f1c1e44942ad81e3180a1efc0a588a688a3114437a48a78032010a450c51d169d223672f907e911715d47b2487d8d32007443dc68d137d196e32d82e28037006c4e4486f8d96274a424c6c713ad087e10f8f5b1a1d20d63cd8ca2905f23cc83a897290233dac3b440998566026200dc81d003635e44fd480b898e23ea3f2c68d11c51ee66e589f08f4f1a344254637811e2242292ca9d111514060478ac088cb1a3441f43ed9fce2c2c3f181150a0218da00dc01b139104b60478888813314f430385e70f71006e00d846501320fb43d34099825a026403243ed87da13b64d981f99b96265204cc52502be20440368127098a233404c81b082372b3c43e409986aa2d6a00dc46507e620bc04c86830132006c7f583f30a9e14f408d88350dd224143b38b410a3623ec3f3877f0aa2131426388111201046e7f588210a7a0eac58b808f11390266367801b1fd6146c2fb83c707a620740fc88f70756026200dc6cf02361f9400d411b8d9e0fcc2a7880b10921ba43b3886f025a046c047889b238a13b444686990d1a378a437c53d1a8e2c5c4824849901620d629e83ab162e2862405c54f1016023c032887f10e6226c15783290262223434c91c509da1a346d3482f87e6153c50383f30a9e1b9415a8d088133021c0e78c050e220d543cd8099098a320a04cc099013e3ccc0da81b900ce167a416c3ab0a3e3862410c08f10dd20760478894803723dc714903d013a025c00d48118a4a049c292815f00da06ca405c08f1c6621ea3d3c08f110911964d489c908ca21623c4d2050ef613c41d487fc88cb1b3c4058eff05761e9c1e984650552204415d83d30a7623dc3c48a0e902311ec77f853b0a3638642ab83ab0f4a238c3b2877288cb202c15d87a7019e153c232854f16d643e2405c6cf0f4e202c15488109017019450a86cf0a760aec1e9880a9023146c47b8dfb12f1202e047887f0752146c70c47a78f4e21623ffc2af10491fee8858ece8fdb023c3fb47a787e6153c50382bb07e6153c85a4789898e1dea257c68d153a1e2425747a18d1a292a3cfc51f0d9e45ba3cec77f19451e5e36b851f075627aa3c9cbfb11fa13c23c0c53b14291dee28f8f6c8eeb1d842ff8d548edf0f545694761877e468a325c1ff22ca40ac7d6864a8e9b0b5c1048b59029e44523a4c11d1fc2073a39cc009000a05fa38fcc8b18fe062c5e5467380b605da13ec5f90ce63e0a126c071036107e613e827f03f20e4c1268f3303d2079428380c10b3e48a2389c2d722811bf62b68e451d991bde02c81b889eb1b6c206909109e9149683d8f6f0505006e79984ff09fa07a40f383910182006c14140038a4a0ed43ae875f1c1e1c44597912923a6073402080910112000a379c6db0f991bb689181b08d83176475746ad85be04647fe4693a1022bca138cf431e0a1dba12ac25504e21e4a2c1c2531c99000e082800282db091442b87612265046e29b816d1f2a046c2c143539e2e0d4a015c3cd0a6e408c01543ed86d60fb2327c0711fd10b761cc82dd0e25192634c866d0039190612282af0e9a1d243a1875f04d2306410245f38be619fa31fc24b1ed102e612580b88c6f02841418baf02b6361a319c12103b118461eb87a687db0fb4522460b8dd2160a304d00d01e1166e16091a681271b342a283ab0a52))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc50583b7203a1f3c3ec8df905ca207481d88f10a7e383c0c088e707b607841fece0f114d0f6e1ed89da84cb16b438141b791ca09944f641b1968e1d9a098c51f1181000e0018130802b06ec0d884c5239d000e40e8003002a052c29f81b707aa114c1fe89e90ce2328c4f246718f4a1d94536896287fb0f5440e82a90a7e19c40a7835d07f919c650a8453903a38a428b82a91fea24e4262835512e506de40e8003002a052c7148517055240ec29f845319e228142aa87990f36383c70a81b688a714fc40e8003002a38a428b8ff5098a15543cd8e15055240ec4344201a03a282a0dbcb5912b9010e021896282970dac467411387aa0ea429f855514d2044c5ba879882270ea429f85551de63dd416489ec821b147428c897e8007000c4bc404396b2260a001c13111ee000c02183d5076a207408686a513c904360a580428007010c1ea83b5050a20740c0810d098e052c00182c107f504365c6851f0a7e23142aa404388a6010c40e89fb078e0dbc338404391ee043414282e5103a06040218a2301772e3428f83d50a7e0b249058f1f0eba1d7c70787110ab6078c8fe804101e60244044811301761c2438a4043821a114c1e3869d103a010c37c84c71456052c4f682d906d6059418c81b70401052e5c6851f07aa0a140a58721159d1be628f83d5075214fc2aa8a690f320d547ba82e713d9010e1428042821b207481d89fa820b0ea477982c91209010e5c683d50a3e14fc164920b1e3e1d743af810d020a383c388855b03c6010c8fe445392f2040422988af08a61bae08085a71295114e22988f68d4b0b041b582e71e01114e40e85a72076282c04a8453153227c200ac01510b108868948043165d005640e82210552005429f89790c3341c447b4593901624022b3c5931305022e6788a15171a202a00ac01500c2040448a88af0586022c386907e86372a0c65188ba8443088430c831b0ace14fc69d8a0a8c3308842b3896e8b5b147428f88c28b27131c4be457d820224522b3d03b103911b609183c505b20dac89142dd82020b7218dc2210202207416ed03b126508860808221103220ac1608cdb10b50886110851b059a08fc4c383a91c4508fe166857c84430fcc080831a822f197c7a64015903a045c1b789fb047e14fc40e801504420aa408b836b06aa0f5416e84c508da20ac1d483f915121d7c09f87110366040c30c446d8a36207411082a918be08fa16ec3d50a7e368416e87fd05821e2216ec53f07aa368440e8e83220a36842aa8a690f4a0ea43b28773116908fe40e801504423a0c154811706de0d54080895b103d088640e811706d60dbc1aa8101047e131411081231c5206cc28b813f06360b741fec53f15120eb44b8431b929624cc48a879510310b762d689d88443088411f881d022e0dbc1aa89fb0a7e13145fd91d115121d7c09f87110366040c6f888f68443207408b836f06aa0404110423f802a207408b836f0a9e3f8c098881d022e0dbc1aa831a8263040449d4015903a045c1b5836f06aa040450a8131078e0aa400a84c5044208fc09591270cee14cc0d9849b09322c142c9846d063a05fc1c8909705b908fe263880b19e22cc44f24221915e147c40f4015903a0aa41b78a150a760dac1aa8221002a08fc5fb83db029e27e4136423f8a760f546d088e30a76053c6a38a88802b19dc09584750d460dbc1b5818105ca3c8c6828cfd190a2f7c6ba8015193e03cc08986f90f82159a110c53b044208fc61a85550f32383c5ac89da847f14ec1ea86eb0d4a0ff46d087630f3a237a110cf2312b615543d2876507fa205a098c81d022e0dbc1b583550202285411081310a36207c11f89fa903f22bc40c8933174e245240bc90f2372205a375c3d50a762d640a78e0f04da2a243ae851907522dcc41246a5859a0b0440f431b922627ec29f85550f4a1d941ea8a6916e646ba11fc53b047e212c8d7826b829e2a2211fcb731da62782110ca15044208e62638a0e8443244c29d82210aaa1e643d28e0f0eca2d644ed831b07aa37bc4b242219e4625042aa87a50eca0c6c4994117820220742a78221037206ec08b8127047e1bac34e83c7063208e40b189a5042a15b42db8eeb19c908fe40e82210376048c0938e21037234bc5f88d150d4a09ac11f899a84d70fac0b2826b0d711bae88e86e48ce31b6c89e459f981e131c86689e489ef39844e6821486330b6460081410b3d08e60bf88a100b22042110c81d13fe284440e83eb05b2300411c869d078e05042cf83190ce238f416c881d180205042cf84f71eae0fac2a784111d2608343748220847320741f58a111c7a153c375823917e1284640e8a1113ff138c4ff499b933634d2508c54f223a1a6c080881d05b2300450883c70282167c18c8f5709ee19c430783eb08223a4c1068b288283071c0a04a118a9e1b945f8854f0dca08e668a82391a110c6e18d83fc91433394687805902fe08540048f728c3337c4406431b983a0d7445089f084cf35240ad815516ca03141f7806d04cd09c66a480c507de03c413382710b7600b4224410187de207450882d902ba2d9c1b58c011dbe083483c861920fa141c063859f036204047e380250ee20c6a0dbc4e300de06da508c3ef103a41e44ff4a038a32328c2338f268d7328542a78cf11016131c1eb851f1ad630ac4be46478d6a) (q (ReplayFast.packedGroup 6 0x40640e847b13b607ec5ac40bb85ca000c112881d008611ec866896281132074021854f147e0dbc551839102a5010e17280030036089429d80890086245469d894a8087022402182e50006089425089a9103a02ec0808117020a164c2b384c719e2052c0b889e4820b040405d82e5000626a41ef80890086089429d881d0aaa09b43cd87a5029e38543b2810511f6242446088c911dd04160a5895d10ae258a080c0bb01120b9400182250a7612844d48105020246b42638cf1093e289a082c10d140223b442f410185ca000c4d48225017614ec2aa91f50f4a214c3b28857105502ee02182e500060894250881d06de02ec08084c50b26048c3e2410181760b9440e8089022e000c4d483df00860894136813f029e04140918f8911c502ee172881d0112045c00182251352040405d4117a07223f2080c4a10ace2cac8d640bb85ca20741b7800313520f7c021822523ea09b4406814f02460054236884681130b94001801b0112010c40e82a9115d0226021881d055244141728003044a1284021881d0552164c04489a90a7615543d287650176215c47340bb8086207415488b88113000c021881d0552146c172822513520f7c04483e505b212842c9881d06de14ec0808554811312842c9851b04da053c471404385ca000c11284a1003626a405d8c0f15061e943b2891510ae24cc1728003044a128400d80bb181e2a0c3cd87110a3e010c48a91e50206022440e83bb06de041408b82d907ca1ecc7d291c11f660d2a08bc2e500060894250801b017604c2021c2e500060894250801b0176303c54187a50eca26a4021885712660b9400182250942006c05d8c0f0a3e26a440e86f30da902ee044851f05ca000c112853b094226a440e818107be02ec08b8145098a131c513813d19e20dbc3e84145822e0b9400189a907be022428f8225103a2a0c136879b0f4a04fc388876523ca215c081810513f5045e05d82e5000626a40e482250942159c08b879313f5045e0e482e500060894250856706361e6c38889a907be147c136813f0176022440e8105020643944bd40bb85ca000c112823905ca207405d851f00060894541879b0e224794081808913520f7c136813f020a1e943b2885713f504161b7824c81770b9400189a90a3e072411284a1103a159c05d86f312d225ba05dc2e5103a000c11284a10ace02ec4d483df03920c6c3cc81050942159c29d8967121a1dea082c36b05b20f9439e40bb85ca000c11289a907be147c136814f12bd022e6368b6e81130b9400182250a76128400d8089181e02ec48a40898a3e07241728003044a12844d4808901161ae44bb885281130b9400189a9044a147c08b8089103a0dac16c8104822f0b9400182250942006c08b8131981e20b4541408b8a3e072404591f4822f0b9400189a9044a147c250854f022e35ac1ef826d029e211a08bc51f047247d2082c3e5076a12842a781051ad60ac410341059506040639e8798811312842b391f51055010e17280418006006c48a400380822074001810114de22bc021808900821baa044c08907e601040018101103a11ec48a892d07a2307456140bba0ea2062044c81d00820b72021c57d0083010405d8089008620740018a6f12120b0466d4041808602ec1d48041103a000c29f812b078e19dc3b391270c72045c262851b0209045e1ea8f4d09360d54582909d236a0c743ae83911c1e415a082c3a9118d02ee044881d000629bc4604089811202ec0214089808620740018a6f011211ec1b58130811302244b190cd13050226021808901770f542cd408985ca20740018e8309ba010c1d5851f07aa29bc29f8475030202242ad81e30176045c14840bb903a000c74189868113383c84a4043903a000c537903b11de010440e903b000625bc0448533078e19dc32340418a36000c40e804306d604ac0208a6f07aa11ec0db80bb14da1d7c70a8105098a242468d8f4c8177000c172881d14de0104021847b06d606dc5fd853f08ea0a140c0851f017606c42aa84c5146a045c0a241b197f61e6c38881b0836f2304098c5ad17f60f5429f82e5103a04ac23a8181026215542628f4d0cbe261c353811707fa1f3a098c5ad17f60f5429f87990f36383c388855b03c60a444c3404380820f541db82e5103a000c5378475050a06040988bfb008629b43ae875f1c1e1c4470a81cd13ba06dc28e825f16b223fa0e6c0bb0363051451a404380820b9440e800314de04c45fd83d5076e14fc23a81810b5a261c13280430ab6078c262811705222302098c81d000640ec0d840438a7e010c098855480871e647078042808320740018a6f207614fc020847b11e2155c001881d2076010423d896f0f3638541004041903a000c537903b11de147c02040898b4e282a020c81d2076000c1db896f14de14fc2ab87991c1e010446d8b5911d501063cd87110f32383c29f847505ca20740c083b5039e0734048808907b6078c0f0804101e61c5a1dbc2e5103a000c5378475050a060426e8e8312da0edc1ea8bfb08a619c428e825f022e24140a2c51d07aa14fc0a283fd87fa2b7208bc81d02561c44395875f0fb6474453d8355022d19c623a8a35030202ec47c445397f60f5429f84750b5a09942ad81e3130e114c45f896105221c8c3c344538a7e487a1dbc81d000629bc81d8e8308ea) (ReplayFast.packedGroup 6 0x118c089911a840b000c0e7854f08c6182a100c53d0752146c60785550f4a08043b290551ca2215c51089451b962e5464b892d123a1a141aa91a4833b0f541d48857040a0dfa089c51b07aa0ea40ce85eb144a131c1bf8113137108160db875c84031e6c70a901d129507ee1d487990f4a1d9442b8e0b213a0d5407082e7106d07ce39d8ca283df0f5c53441e586b20bd20abc1570d5905c63f0872f0f3605c42aa41cb821e072a0e7c1cf0a7a07920e7c1cf017a07bc49d8b8d10b107be40391891171074605e8818839f118c0e740918a7e147c2aa87790121073e0e7853f03a207963d58ad481e714fc53340918f32383c894879b0e22147c4a491fd012203cc7078220839f073c0e8ca1912f2074447b82c91525074605e8947022e0a2c05e8914839f02f449941b79c1e382c0b8cf07225105be1ab826a82bf1d745bd4127817a24ea08bc0bd115d04067488a72817b02f40808ae71429040608080bd142a152c0af8efd2012146c342853d0aae20fc3d540bd82de040483281db071240dc1c38125036e05bc08087cb017a05c409340bd820205bc3e58117017906de0ae84e903a1045e8c489fa817b04040b781db071240dc1c3812520ca1f2c80c80bd022e073c0e8813f02ba06dc42582d706ae1d620e8d00503c9073e2748100839b07a40e4c2d706ae3ae20dbc26121ae21120b8c96f020a258a0b7c17102de02f400189591a0e20aa0d8ccf30aad05c6460816f8a76299c47b414b820a238a060c51f07563b8a05ec0c10202278483e8f9502ba02f43568e71002201b427481b28183052c08080c11429052e0a58a9d0fc23854326414b8296040406081b102e206dc0b789fa836f276c4b189f1036e26520b8cb6513b605c44f841b787c2026477389ec83630f5c0d8859b12f106c60808fdd11ed05be83e8f9502ba0db405e86ad1286319a0a5c10101823f746e583dd029605bc0d88a0502020304517898313663b9c04c8a2a83630c845028171145d05be08080c10006273c0b7898282970f7400181b7117a235c48188cb029602644758ee711fd030683d80c1017a39c40d8414b8296232a0dbcb4b120106c60af84dd1a6505c66a4815502b6099c1e08ee71d82069c138416f87ba0d5c561416d86b20cba0a5c901037a0d944c141018202283a098c3ef03861a7482a8537231a0f3408a8ec704a20e9432a81f306050406098814b003604040b68a1515ce153c37280030c0221640a285191416460c4c3416d82da006a080c10102622afc83d8a1520fa131c29e85190aa21e647058380829716f450a814b02a605b6263853d08aa286a0a9c0031391052e08081310b7a285423384c70a7a1464001814b0f063ad20a5c3ef03861a7482a8537211e39448c683cd02060454763848304a2197c1d28af31f06390c18141458cc634fa098ca0f020204c40a5814500061804062801b000625e450d89fb0cc60efc8d18cee829714640988101018a1bfc82a908f1ca2045404b8fc905063ccc7138cf1133222dc9014131941e25e40a58101018a006c00181310c020fcc2a786e5048a0abc1e98a1b0cc605bc260858517660962098c14b07e60404062801b0006153c82a8e510c16040c0438329026227820a5c101028b03144d4413d874e04f2098c245055e0e9c1ab8641040a0bdc3af865f0e7e42a47c140c58b56352406284fd0a12056c0aa87c918d618cc008412780062562080c14b15ce04c40938101028a27ca0a5c12702021e045068239105d05163cf897c8203049c080885c826323ec093c10111ee049c09891490e221e6c6518a1515ce27ea098c13100062b9c4e04131800620f44e3853d0006131c83a8952824f23dc28c8101024e043c1b087be824f0f5c28c8003022e30ac4ac411780062102086c76516f504060808a0e820b2a74700857682031464080801b11ee45241d891670e221d7c3cd8ca3021a04145738781024e04c4517410d80360f5c1b083f8820314642de878102020514086811720de45220a2c1010b7a2d9406282670a3204140a2814b22921c443af857713bd052e00189c6828b1464651879b0e22475407841018b7a2d9408088f4827b0d5c308413195ce3b9c2b389b3131628aa093cae70aa21e6c3888fbf12e9045e0018ae7139d04365738781021a043c23384c7037a15443cc879b09f61c443c1815103a10436001801b1a922d9409f84af137904160828117021a420c4fa410d800604344b3898d13b20a744cc41178b7a27d2086c01b0b7a270a082c0031382131c29d85510f36259c3888fbe820314f428d84c7017715443cc8e0b153a2372045c3c11ad10226093806f0375010e78e8f05089101064718015829e12ba001c043103a29bc00a82e50006089429d801b0082299c457404185ca010400ac0890a360052044c04314de207200ac2e50006005404489a9103a06044bc8a1b0116169c477408b827a23da00ac2e5000626a41ef881d008604ac11284a100360eec1b780bb098a146c0458015036a019c16d91ef2245022e044804305ca2074001822513521f2c08088f70116169c43541018a3628a441540bb8a3620741b783bb0086000c4d483df025609b409f86ed07221012044c2e5000626a41ef8043044a207433b912708f6177c0448a6f0176040442b82af02da1d740f78e0f215a2d641aa8ac311c5))) (q (q (ReplayFast.packedGroup 6 0x14fc050809d050a147c06b8557003227ec05c8117014100663cd87110f32383c00c41178756045a078c067013a092c05c80a107d6099205cc0670172027604e853f0142147c0338167241226a41ef90db0aae02c43cc879b01e227847078711010e2d648d981cf1391059e0b389fb013a26a41ef81cf0142147c1d581cb036e0ad4780416782ce272204ec09d1352118c49d80672412097c0588a190526278204ec06704ce0b9404e893a84cf019c0b3826684d70ec43cd8b790f49059e4fd89a901420ec429e84630142147c0b38a1884cf027449142658a7a147c5924019a252147c4ed91d31be2006417040b9817224ea12fc3bd07d21014713815b02aa069430440a188c6028212bc36b12990286033854f0142095c132890504ae0284033854f04be099637082619cca0e4c7b4425f84c2097c12b8909119a2d3448387ce84c3095c050854f21c6236212fc0670c7e23da12bc0671fd623da050c06711ee0fb45468feb0142095c504853f138209668a389fc84af247c49889350a7a451a050c8f700ce0284585851704ae46f405880f084af23dc03383ed128e019c7f5863f07da24741e982bd084a24f201bc3ad0a3a14fc44b8fb9006d03c603880f082db181c16b816c84ab0dac18c424d898e280a11cc3b506cd08962918a8e8443128445b41538792054a103c3d9130108163419100840312844c941fb838a0c2a0f7c1c305f9005612b8014839f0b9411240ff81fe196a047c181011d072e1e9837e833b1b2429341678dae42ca0a9c1c10b61049e0e287b0823b16fc20e41178d9e3dd2086c69f0e0903ce1c785fa817b1b5c4f5409d8172006a033c979002b049c079809d002a1f2c47b401592f2283c05e80030a32019c00a81171436198c3dd87d50fb21d2c3bf810d0a7e155a086c09d017a412c086892c822f275c491853f1a75005600a8153022e1eec3ec8df920fe23da08bc067143500560338003002a045c42087bb0fb237e441d411790862024407409191e6246a033c015013a02f400183c100ce1b6c0488e51093a3e9c55f912b041e045c08e8a5318d10476001802b12461df448e819d1259045e4208e510db60f0482a8fa7203e177c0438103093a025e41b90531095024604e80670db6005405581011879019e50c8067000600ac03f89c880cf019c093853f0c31019e00a885880833ec47ad81ba802b118c00a84c5013a000c02080670a36025c1aa836d012227b451189d3146a0ebc16b86630bd607c435540918082000c04e8015098a019c001809d0ec201c404885ff0006255c4eb82c50c6a304c11b8d54812f0054262809d00e206e402083bf1d82000c033854f0dc23e9c3b0902d0b41019e03883bf03821a7482a908f1ca2174c2c58067022a025c3e4811706da06842008303074a095405f85bb0892017c2db904c822f415408a8e510f92174c03881b900b611248268f3b21023e0a020c11701e623ec08b811d02a6027447b804102ce193a020c3af06aa0db402089e082cf4524390815f9c1e04fc8944117817a24fc0af811702a602f4810894a82bf02f449f809d0782045c0de811d02a602f44a381670a7a057a0b3c3af06aa0db4496877d0e25057e1d78ec10c9e24740b287e905ae24b208ec11d002a027405e859302be2874262859f036e0db439089ef0f89057e2638a14823b005405e8c0e813322ac26388a88123179c04c4015802a054c1d785eb0d51005650d809d017a000c1e080150cd21b6c52d8d69081a46441e7811d0122057c0e588291199024649181cb11b1010616b81f122810056020806700290106020816701ae024447b41678082035c00181ce8083005403380bd0006248c29e81ee802b027428d8041024e14fc0b3904b1d4a28bc513801513e1059e0208127039614fc0b341d1882a251204cc1f1058a1dd2020c09d017a0f0404c86690db6296c6b4840d079e010408ed055035a34ba020c003023a057c0e5804082bf22bc49f891d053a24b208ec9230396057a04cc003017a027404c81d10a7a07ec08e8a2b013a288c00a904b13d907ee4e990551ca2288404385e70eb61f9c4e389cb002a2a9c59389bf0d0a26a41b691a483a3248c4a3811d9ca2021c2f3875b0e8a04720e5c53f0a36025460b4099800607ec0e8853f013224140e58a2281331ebc04e83c100820db41f180991d8223320e5c095039507ee05e80031246251429d81ef8a3622bc49f90731f7d079607a817e812314fc28d85550f361c448a480911445010647d80411201074606b81cf93a6024446c419d841235320afc8d511ae0054468409d813a27ea086c3af03e2079204ec979021a02743698858821b027428d80bd2306206204ec09d021a14fc488410d813a02f400189211296407408687da813b073c033809c822714f40f74067a0aa394451080672032174c2718b8508c610a48338448813b02741eb845d16d1027629e8003013a28540e881fb0a3615540db815f1081027605e83a9039e044c092893b07aa02740ce85eb04021314354419da03228ba04ec0bd039e24ec29e851b07aa049404e901d04021f642628fda813b049478d809d03b60e2c1c390191b9606744f889bb02ae1f2405f9158840340742f587cf1636383c1aa89548227000c2a78113040a1b943008d3f1cde28ba089c0bd039e08042a782050dca) (ReplayFast.packedGroup 6 0x14f41eb80bc8037023c44a801b00da019c1de80dd01ae3bfc6e58d6913c108e66e58699003a1f940f389e481bb08e400d806d00ce0ef400c8eff1ad2099a06dc06510c1006e12489fb00da037400d845d01b5092611c806d00322162122c06d1a0e23a211cc06d01421fb20f3c06d03ce452206ec06d014203720a1c06d0f42228a04cc06d0132050c45140dd81ba24ea100c06d040105c629f806d02e107de1d9853f00da1e643cd8e0b036e385435f86bd0d521a9c34586870b9e19843d440dd935208e442c40db874e2b1200fc0b3016a01b461d879b0a360f8c29f81bf074e13c408980bd01b6037430687b50dde2a6c124841703ee0e14174801e817b0e9c05e423980da17a2104c06d00063bfc29d884b029e0d74544420787860dac0a0825505b23d5c60084cc840b26ac12f42019cee019a0d8c065142a14ec28d806d11de06c442941e78e2220d20f1c0f90271073e32f8d5f08b101960368065019e019a0e5c06d00ce21e483a886c834f2014427417380ce1fda08bc53b00da155a087ce4111c503c6125837c81c73c0c47240b980da028204ac61b10b101b65c88753012a02e40718a3f00da3b0c00d851b103a0aa40e7853b1352080436181e3181e22bc0de888d1d121e6c48a808d0d6617dc32f8a1f125a136c49f82b70412119c22b84511af5038e05c809500da248c334801a8173025405c8a3f1d862074154836f00da26a410083c10d86099407185f7080e0e4c13f80871159038e28d82070562159c39640b980da272204ac6c3022e2124036c54f01e20814078850101c60254728808700da03c436180b90cea3fbc8c284f3115a2e9205cc6c3012a12741d780e3012a394404386c3203e177c03683c101e2102c27983e9048a0ac45d282692162334a04ac0f10f0a02e428f86c301c601b407880951fde19d204acf030e4a1d2c3938743011a0ec416181f1012a184c13185df0706411c82f85330cbe0be40878a22817303c43c2851f00da038c1e080f10d8613cc78187210e22383c3a7879b19a62e9457390ef0ad63e9c1aa8f7f0a76098400e855305ae0f6410480b880db03c40368b2081c7038c078cb9101e219a418240f1972201b436180f1034e05cc52890b70d663bfc32f88cd03ce26ba0b9c265034e254417280f102e60f0488b4173834e254403688b3015603c41e082e50d8646440b941a781e20f04047826500da1b0c11c8a51149a42dc3598eff0a2e197c0e5806d1dfe14ec06786c322c23e9c1368f03034d09b639087111c1e1e6c6698c0f0aa508e6078808f04ca08e41368065051a21dc28d8b2b24021cb2136c0f10d8608e480f8af307820b9403687cb157e3e9c84082110c760a2211cc06d015603c41e086c305ca46441328f49047207b43be82b7188109063f2890084732644669872f0e2201b428f8238840f3cfc4c840f18cd6023c53082e5040e0efc07886c322c2468c7d382770d8e432c66e420781e21b0c8b0851b04ca090413b82b703e20ec4864906a81e3023c13286c31e1e298466980b70e5e1ccc388874701e209dc83f820704821b1c1df8fa681e301b436183bd1dfe3e9c07886c684cf372c425426580da216212fc96b1071097629a91a084b313f4283803315fe125a026c04d02ed08e608091b283c701b440c41d9874e0d8416683f48173129c196409f9dea3ec40ec406d8d8602e45c881e3013e01b4437409f80da2e4405c86c303c6027c03286c301722e440f1840d00da21247ea84f52326027c12c89a912b215644df41e3a05e073a04fc0b9139d01b6036904f172101b623185010d86118c12e823917220db412f8ae71faa0f04172840b07260f3c5d2878504c213cc104826503c6465c003800500da027c51e41e384c20b5c1d8851f0a7e06fc279827904f6021c2fc91b30e42383c0f1826720063c541af8a1884cf0a1c673426585ca1b0c8c888290ce9098636589ec84bf02e42b5425d88c6038a12cca790422096426e869284b32ea48218f09041d02561d880950bce1d2211ccfeb0b1502e640e86cb0171069e45780f111c502e605c81a70d8608e47d383c101c508e605c8dcb13d9079e263825c834f02e43414167871247ea078c35901e102e65c880b90cd2023c5c886c3034e372c36340b9972202e427a8166839712848e2887304ba22620b3cb910172023c0b3920914c1059e3618b91022e21245c880b902ce1b0c25086c7081a13b41aa80f082cf1b0c8b08f0e81731b0c5c88117011e02e208bc7cd103902e65c880b90d86059c8c9888910e621fc08b888482cf059c5c88ee707821284361840d06aa464434c84ed003a21ec0e5882901e2258a0e5c77d19aa0ab448a416797221b0c0b381a7a32629820b3c6c3109209dc250864b105213b208bc1f1055a091411c40f187be1d32062cf3303cd02e6231850108c602e47f586c30b1502e605c86c30a9e281c8c28e65011e103478783e514c20dbc36387cb04c221243b0814f125209dc0f884c7018a069c64e40c5996240b40d28bf881731b3c08b80c50d86407c2f68af3011e02e424e84a10a9e15344489019055203c208bc6c3093a477a078c5910a6e070433f8ead089e002c0079040818b1b0c24e868281731b0c24e80c50d9e18da050c08f0032225204ec2591411006605c80a100ce0274125801907ce099200cc0f10172)) (q (ReplayFast.packedGroup 6 0x19400f808e817b007c09640b99ad221f2047c9c521462102032c01f002a236200fc06d0142007c04780bd00c9023e05c808f003601b403383bd0166044c0648e410fc22a74683806d00ce0ef46b4884a819301b4683886a817302e40368d0710b102e606d808f0a9e1b9400a806d21362032047c06d0142023a032c01500ca132c439408f81722072032c08f00ca21c205cc0b9003e044c064806d00ce033c34c83c1003604bc28f824b07ce1a742628015022e004c3cd83a50e2203fc7f785050471032604580b980da028400f80b901ba03841d3835b192e1d7c388831301910386089806d020a00540a9814a81bb02e431b806d00ce044c06780bb84423b8205cc0b9017602cc00f80bd8a5601b42508d07091502ee00f811300da019c1e580b3003602f405d853304aa14cc1eb801b04960f2c28f83eb00da153c37486b50d6e1e443378e5323ad02ee0368d071a9d02ce00a88f6803f02e400f403f802a22ba00fc06d007e007c059853d0176147c2aa879b0e22409406e80e1029a048c3fb40e18a7a01b428f85550f32382c3fc888f20ea2a7477f888081bb14f4036851f0aaa1e6c38890250f4a1d943cc8e0b002a046c06e82ef16b6072c2928efe81bb224c447835716b502ee01f80dd0a7a01b405d851d0aaa1e6c38880c881bb00fc00f80bb0a3a01b429e85550f32382c00a8d4111c502ee00a8908816700540368067022602cc54187990f36382c3888a9d01760534071884c817701b408980b315061e647058a9d0f3602ec1778b5b13b502ee036811301662a0c3cc8e0b153a27c2059c1130a7601b400a80b3022600544c440b38a3a02ea00fc03f003e02cc07080dc829b006c0368eff077a435454140e18762147c00d806d01c214f435485550bbe1e6c38890252366021c3fb8e59024741d443f40e18a3e01b429e85550f361c44812889e81bb0384059c0b3003f007c06e812306c22d6a091c51f0a7a01b42aa879b0e224094448401f807e0374091806d02262a0c3d28765003e02f2091c06d02262a0c036885307ae09ac43540dd807e037400a80db12120b34555403f80da14f401f814d024603840a6c06d0226053454187991c162a740a9cd07109505360368067019e1a64097c113002a1f9400e411b8fe215dc3f7403f8a7a01b401f811b0247147c2aa879b0e22409468387f6823700fc070c015104100fe00d806d00ce00fc56c806d1a0e01b4033801b0a3e044c541879b0e2246cc043812f0a7a02f41eb877b059e219a05ec015036100fe00d806d00ce2b6406e806d00ce00fc29980e10796005400d851b017a095448240e180da005461d879b0e22393a06ec0151019036e00a88ee807f146c036803f074e037201fc51b00da14f42aa879b0e2200fc064c08f002a044c77f811a807f00fc00a8065047100fe01f881d016701b400d8ad900cd00fe00a851b00da14f42aa879b0e22069c12281e711cd00560478014803f0f5c0ec4015912a036c00a801f003601b4033803f0226038428d80b307ae01b4525868d024624ba059c0c9003e006c0368067007e038412583c901662494091c2cd1fb102ce0e080b281c3146c070801f07ae006c0368067007e044c525868d12590386064869d003601b4033803f03821ca449040c9803e146c16686d08167048c1b58f57002e197200fc01b00da019c01f8113003e02766e5892c806f01b453e91f8803f01b4033801b007e412c499401581b6146c00a8037013a044c03690cd047e27c200ac03707e6027408981710f061d5403690cd037e14ec00a801b050a30ec56b883f237a1e642d48687016a02cc70781b72252053425584fb0ba2007c0644037813a01b400d80370c3a044c86680e102260f8c03690cd00360a144f889db187640ec0fb89be81c319a44ed409d80da019c00d824b07d62c4a01bc11302e21e0c3aa806d219a06fc29d809d07e603844f68037017a3a6c56b91bd0aae1a2c3438605016a02cc3cc8e0f036e44a40a684ab09f627c4064c11300da019c2a78e35137e19dc06489e481c3027400d83eb00da019c1258ad71d0a46f204ec11300da433406b8067019e006c04e89ed1d36297c45b40c980da104c06481cf0499027608983e300da14ec00d904b0aae292c3cc86851c1e44a409f8b771382006c036806707c6412c86d80b104960fac089853b0aae1e64155820b037e292c7079129095613ec225809d0a6e07ec86e80071b0d00f612583eb1d2a392c106803d202609ea06dc0b90fee036c00d80e102a640ec4204153822614ec00d806d00ce00fc0e0881910a6210443590cd075a487c425848110cd038606d801b00da019c01f811310320f24866884b07d6038429a825d02ae026c86e820b1c190386036885d03e621aa06dc06d0142036c00d806d103a019c08981730d3a0704036854f00ce044c070879902a62d7c420415380da328c6a7851b152a213a070c01b1c160384394884081b702e40a980db0fee006c036806702e700fc0b9415382a608043fb415382a60b943fb806d079a14dc00d825500cd054e2a786e902a6044c3f942558bee44e470240e180da03820b9c06d0a36045c3cc817300360f9c036824b1665054e57982e5210201b442e8ca30f32382c0b9801b00da092c0a983eb01c1044e036806700323bfa00dc01b135103761b08112817b) (ReplayFast.packedGroup 6 0x5400d803713f6028401e8067012e15241f781e90392278204bc4a103a224b43f0813d1c2a0b1c3dd89151cee24fa033c84b012e206201ec03d00ce252c4f880978a920fbc0e6406783ea3fe44968067122900f643581f5103100de00a803f00363f5c1f5803713f6286c04b88190a8200f43dd893f1cee21d201ec3d7074e1f3c3ed8e0b0eca1afc301803d122a0b1c1b083f6812f00fc00a83eb006e286c42c8285059a067201ec1c1079237fc04d803c806f14c40e083cd20323fe436c847d021a2bcc2f9901e803700fc00d80370d461b8c4fd8097015a0ecc04c4037803600fc04e80b313e221ac01b8a34816700540fa80a1015b24b440c8037128d02861d380998a86026204ec01b007e005450589db03ea0b5c4998359229902660b789e080db0b4c1638984803700fc00a806d00361a8c3718601028a283a036c3eb1fae14c480c812509ce076c83286e30716159428384971df2165c33d8e472259006e01f8fd7127627ec01f8015003628d4433806d130a00ac163918e80db0fac1258a9104160aac1b0875d16e5006e4fd803f00da27ec00d8e510dc64604435401b93f600fc298801500360f541d3801510b20b4c1fd875d05ce06dc0d68cfc803741541ff86e30c02261c00d8273191d01b61d3801507d6092c548820b10b20f541698d0107f5019e163813c80730d5c204403785a604f200dc6cd07ae3d9a00ac03f002a41644e44019a1ae1a9a00ac01b003200547eb81f8803700dc033801b002a00e400c8fd70d920264092806d05761ffa01bc067002a00e400c8fd7006d026629885490f5a43fc1ff401b802a00e400c853118e63f5c2a486a305ca0f245488e770fc60ffc005815b018a015402b801b006e217436482bb00db04f44f24037806e0aec42c40378d9238ac4f0401b89421a643008fb70442364c6688ddb094a37840d689d90646373a00cc003136a00e435180150942006c1f98a070dca00dc15d806d0d3200646dd406da0fa01b473b87fb20c901b600182bb07e61a8c3728a0705ca168a01cc0391376005404e8c731fae00e403682e5013226841d39093132a26dc1ab86cd0c21027600189b5007301b401f80671436005482a811505ca02647289019079a1a7429885490942070404e8abf1d8e3a8c03e8515124e00e4239409da0aa045472890190d3a0aec2988fd70a920b9425081c10be2026c227851508e6194c57986c3027a278204cc5310a92070480c8e51211e1b647fc8af32036407a033c03f002a3f5c250869918e6019a036c837002a00dc2a4853100da21ac1e690551ff23bb472d81a280db00dc00a806d0d86025e27585c480db01b401b80151fae212c09e808f857a219a036c015006e31cc4294015927601b400a8859170e26a2036c9fb0f96283c00a89fb0f96216417286a30c020344331861b18c9019e110801c8037006c00184a120961922032c00313690066001866c802b26a400a80d110b2186c7e0401593f60054032801901a224f410283bf0dbe3e9c7e184a10d321ef40d0806713c501961df82e50942394482a908f0db642dc0438103022a407c7d381fd2256177c0bf8065011e204c48c806d1215023e2508699129e263c0a7868d03e232ca036c2c30e81019682a83bf0db63e9c72890b722560454250817f12760efc36d8fa709421a6429b90b71cb6019405b89e100cf053c3468c5880cb0efc36d8fa720aa394480f85df0206021c85b8097104500564fd803f14363f0c7d587cb05ca1b7457b8053209217bc0689081081a084400a81a900ca2474529843e80cb24ec05b843e802b0054433403f8006285a01bc00310c9007e7cd83f08037000c4fb4019800628ca00ac83702da212a009c35918b5000e036801b003e000c40e83c30496044c29d801303860fbc71b80150bea183c72582a700aa031c28d803701660064043906f23a5006612583c3042602b200ac03707ae2074089806d0166147c3d080b3006e0924060801f00da000c40e801b04960064067801307de00544f6403780da007c001881d003640ec00c824b019e004c1f780150176044a00ac3c30e6205741b58b67246a4382009c01f103a044c036800300360f0c0098067002a00dc72087e1082900de01f801580da007c001881d0036005403380130a3a044c1e190cd021e05c2009c81d0226004c01b8065013a019e036801f0006207400d903b0a9e1a6c12b4065803e2074089806d0032000c00d903b219a01944ed83ab171a0822032c4810746095a01bc01300ce2074032851f022614ec01b83d7011e1e5c23289ec811f01b440e801900ca00dc0898465102900de00f881d0226006c81d803680cf01b440e8113219a01944f6801300ce01b44704067803e2074089806d219a006c81d89db00cb006c036801f0006092c40e903b0786153c03286e716022c0c32e401380da007c001881d0032033c089801b207600540338013116222940328b6b07ae256c04c401380da007c40e8113219a000c00d8019002a004c24088e280cf007c40e811300da000c00d903b002a019c45888a500ca0f5c28d814280cf0054036881d0226433403389ed0a361f9474d4067803e2074089853b00da006c1f582d906d61cf484a40658d3a07ec103401f80da028405e801f00da019c08980cf00ca0ef405c406580da019438891c280cb)))) (q (q (q (ReplayFast.packedGroup 6 0x151c08241b18302090a0d6c6cd0529025e15b8096833314cc0cc40b781ae02da0d5c0d7013903261c780c881b7036c01f41a7866600fa040c08103bd03ae0758cc9095a3772015c02b0d01068e12583bd07ce0e920ceccc71baa129c6ec419b8bb61452085c547021505ae48b816a8307170c02e8547085502d616682d1056e267a056c0ad030602d207cc0f901fa05760d9815c830f3c9450c40ad815a306c0c3818b17990666337846a832713ac01f418f89ca00fa0c2c6cd1265060e0c2818d03122f3a0bace691d3e0a820b9c7a710c105c643586c910a505be02d8ef681ab020406a401f9caa007a0b6d16b22ed05060a082ea82d30f5c5a8875d1c160d8c2a28a97154e2a2409f8685081e28520b1c1ed06550576071889482b3113c2ec899682870ef48aa8f0d0b12050a0abcff300f905461dd8198821314a43c181090992119c0a886f482a7283c4e486631435053e4e98a350cc6288a0a6c5450bf9052e27081b280cb0adc032414981060e920a2c399222502161289089010a0a847228e470d81050e78a8b36827b26742dd41318846133a097cfcd13d904b64bc85ff04b504962b892268247222c3b8411b8542160c152411788c200fa08ac0f3066d044e297803e822304440898d55047635b2089c235045a36a2088cd9d1b9208c46ae410f87d60d4a086c8670d9a214a085cf350ac9041626c8b8b06863fb205ec4790179024e30b809281ff34ac5f5818b195103c65d08dc281d7128c2528cce81d3065465240e38e3e038c0c181911949038e5f2818717a503862348471027103762a384e11e21036e2978bfc81b312cc0b48514819b14b46c140c3a17e1bdc10a40bf97d230dc06c8c60816b2e045e9818f18fd02b6056889b032a064c5e440ad97aa33040c88c8080ab116c45f404b8f462bdc05685e7016900ee0a381491255009e01d81c5071a070c1f3804b017e030c0858027080a00a444a805502ea0da419d80ca80ab2a7c52081831571012e0e381c3019a01540258a4115c6088c56f40cb8eda032c0028410819f1b7c7e2403b871a0f9c202803b018603ac013403b86de07140e38bdd0076004402a80cb8eda2c242ee40c9873a005c18a40c598e600fa060c3891785000e0c98002817b395c75e40bb9a4e129468f40b997be035c6738b7d043a33548a88b0901962eda05bcc730139000e00184d6816b000c43140b380061352056c003104d02a627581b88143158c224409f97e23ffc697407980f203a48b1409d8a6238a400f409785720ad4428407d870e3d8203ac531167d019e3668a1880570d1c5b8801c803f007c01f8013142a13842a3853100cd007e01c8013142a3944015801f02623b6483d401f807e4154015819f079a39442988013142a07042a3869d0072423c750851508de138455f8ec700f601d400f8435064d01d601c803f20aa00ac0cf81a91ca21a741e6809d0a623b1c03d8013142a138401c81c1086a12fc1a0821e8057004c50a81c1007e151c298869d007239448478ea10a2a11bc2708eed20320f3403a802b202219fc79d8c8c80eb004c50a8039013d00ae01f8e510a620f3401c8013142a02a46468ec700f601d42a384e11dda15ec55f85df20aa01f40d0835503821a748478087005640642b286c31cfa028404b83cf10b227ec03689e1141e272449d89790a420ebc16b84f90e02091c05a8110815300fc80c8013142a07042a385310d3a00e4728908f1d421454237867f09c201f41e6802b1dda391455f8ec700f602841b9406d80da066c50440a19f420cdc40d8bf480fb004c03e8a14813b004c50a9055202206ac0cf80a115e602742e440a1a0220284321809d1f05028680885c8813f2afc83d407d9ca2423c82a81151d9601f427190190a6e1a740e081b9096a174c224409d8b9610dc22084bf162a4574348867e812f4784054807b0ea1017e0018d991b3636546488ebd08f2134201cc0390bc2004c50a8ae70792070402f824b07ce412c7f78f4b0136056404e80f1013e18f431c87dd156609ec04b83010749027e1f385111c8e027c3ee8a3a813f070426986e1074a1bec82a409d8026138c50a405f807217840098a1515ce00fc5488013142a058c006800b170a10a40358ecb01a2017a04cc6431aed025e3f183c907fe075c3c58f2e80bf3cac02f40678aca117c3714039807e117c01f80390a62004c50a854709c21b8c2b240398026285401f8a91079214c43f181db1bfe151c2708b9f0be21a740058013142a07042278b85085201ac08e844920222efa009c0130037416401f40138026272200ac5492185004e00a80130d861274009803d007e006c00a81f513f624ec01c89e08037004c361803f002a006c01eca1b0d9227ea01bc0370d921b145044037946a1b34505401b87d614c40e083cd20322bcc80f85910cfe3a5400cc24b08f9004e01f8015003631cc3e58fc3020600dc01e801300321f7c4968225127d006600d87cb002a00fc01e8c73006e004c7e181030c0204540908fab010e3d1c2988067013e25e400c8a2313ca217416585e50e8100660f883b309421a6433185230f7635cc00c87d70f4e27b43a182c30bca2e0a033c3b3002a0f9c1258e3f06aa28e462d860313da212c16886f08027252c00989f0807b412c00d40378f963d1c36e8af700a63fbc7cc401b807e) (ReplayFast.packedGroup 6 0xd6c44a8ff919ae28540bc8699015b0474050c69902f202846618d9f049e0b4c01d40a182f222dc097813105a632e2005c057022a02b4005803f1fee00e41ba83c90a6213942e980a103ba45443b440a1807e13941e48531038202842ae9007203e17540ee400b807e02b47fb803900ae04541ba835b19ae002c06cca1502f21a64078400b807e3fe47fb80390a62002c18b90c70b922e2c42a400b807e151c34e8ff7007214c40e084490ba62e2c90b80d9001639fa056c03f1fee00e402b811506ea02b4217803317e502b601f8ff70072015c08a8375112a335c082856d0b6a109c0bc8431015a46745f9411d8f4e05ec6614105807e04147fb803900ae04541ba835b112a1a7466b8531023a151c21481990be2049c16a4199807e151c34e8531038209f42348199211614542bc844d1ce5047601f8ff7007205e40db4105807e3fdc01c84e509be10ac00682d480af00fc1e4853100ae0ffa074c0e90239028e6ff803e80af00fc02b80a31bfd026e1258ff31c71015e01f8ff7007204541bd803f079214c40ee809b0382092c1f58e951fee00e415182a11c3e0d3c1a4839d05be033c5878057020a39ea08ac03f0792092c7e183e71e8e38fc82281fb022a45c472287570a2609ea08ac03f1e8e0f2412581fb1c7e070408a41fb807e38fc7fb803906ed07de1f28e091ad1030664c8133005e00a4060411d97a6337c0db409181a617fc0b58091175902de0cf80b681cb100403dc6011d42070476385ff00f6144428a839d002e039425c8433084e10b42ce924081cb392408e92410d2e195c0724189a4622ba2074c061036e062407440d7807e07cc06b81af0d1107ce36e803e83a311c433c40a983e607dc0fc86e309c6059405481d11eaa1daa0fcc36d0dc507de37081f389c6059401f81f306da067405441f3807e138c0b281f3086619e427f8fe483e700fc2718165006e06740e381b9067a2f9a0f8c06d10560b1443341ed89c200fa0f5c3d513ce07820bbc69902ed075e32281d6837b06f466a8c2f181208dc8a58c4a837b08f4111822f187e30b48a58c428073416401c41098a8206f4385872f0e2204245c441e7899221720cdc04b0bfe34da0bbc17300390396072819a814f029c8b5817683b7076c4c341df895a32e20edc5e31309076605a808f90a6023c41b4153874e1dba0a4cdcd1ade08cc6124119a0664422072c1490a29015602a85e71181033e12583eb0e520392063ccfd094633ea05bc4452269020616689fa80cb39845be4041808246fc01f80410012035c3de86df06de039c0d780d100ca3fe40408fbd016d020630081531b8d010601f819307ce38f482280c70f7a38fc202838b071a0e3c067852d008207642a384690a2a020472490c71dca2c6421e8ce4810311a42a38b8b097a39840409110819f00fc1f390451c7a18040638e3f0f7a064c02081df1a2208b467040c783b600fc1f38e3d0326039c06783bd049636340a181d90a8e14440638119036609bc5be4119877a092c1f38511034246a425e910f20622e6401381a2818f033c1de824b007e0f9c71e8d8d03b2144407381db0326035c08c81a103d6031a08cc24b03663bbc8888033004a09e2067c03f07ce411471e8193019e04640f3888b22ba07b42348b8b085a3bba0f6c03f08be07620f3c52d1c36123c0ec85070dbe159208cc0cf01ce00fc1f390451c7a18040f381930012035c5f68dc701be425c7628c38819f039c0ed803f07ce411471e80d7034207ac063860117da371c06f8c031871031e0d080e7007e0f9c8228e3d0326046409480cf03b2151c2078e4917323b9457d80c71b8d07ae01f83e70326197c0f380cf03b2151c58c842d1fd9076634c81d90039033e1f386df019e3ef41c58a150d3205d401541e7807e411471e815283b700fc1f390451c7a035c3e58fc31f563d1c0908f970072180407381db03bf0b440a741db81ae3b3c6e341d985a204ba009c0131429075e8af83bd072635da032c0d7015600b60688bb6804b00b476440218042009406040098012117c032412d859a0adc4d040d5861e04ea063c52d08d23fb406a8514801300248df40b7856e13b2032c0650013002401f403597c6128c5f2400987de41e47eb81d707de38f400a80091b0a031c2a481e920f207ac7eb80b70396035c2758bdd03b202ac01a81db085615b40ff812c806b38f47d6843b006a0684202838b0dfa3d0c85041db81ae02ac2248b05025b411409641d984960ef40a18fef027a1bf4050841b21e1075e34c801d059a22da0dfc71d016503c638380f11b7e12b46e240f1894a03c20dbcbe11a1a062c65040a58e36029471841af8a62004c7f28a14834b0bb44e440e7836e00fc073845f00d601bc1b781a506da06bc27b81d11c9217240df41d1886a12fa0e7c0cd087a141c777407d8726453c03e41cd8d3200aa0e5c45f007d071e7978fe4836f06940d78a15036e10d401541b7836e1a620e2c1c7038a2f720e4c095201d06fe1018eb0836f0dac79b806f024a080c2238eb081df285401581251e31039e07788f700c201c442c89fb011a428c393870f059a039a0d4c3ab05a6385a0cec5471de210d484c40ef807e02740d480ef0f59025e05a80971061055e1c9838702ad02ee05d8ca681d703ac0ce41758e6e05d2025c5df0095007e5a2801e820b)) (q (ReplayFast.packedGroup 6 0x286a087c0d30f8e043a0dfc1d3037e07120e9c1d3037e36a20e9c1bf1bce18a46f241c5838a37ac3138db0838b18c43128dae837f06fc0e2861f0c5a36da0e2c1bf1bd2188c6d641bf8c4218bc3158daa81970e5471e80ca833b349c2518d1e80fb0e1c03e40d59c42470205eccb7094a362a05bc43d016e03541f38ae703da000420f8071017a274470940d581ce01bc000841f03da05944d6904b007e447409d40bd9b4a07ea03bc9a710cd01165048867214e241200fc2b3106d0006035806f086a111c0008d1f087a345c0c084a103da039c21e819f003e347405e823b1925007e6de8dbf1b8202f464a4001887a07b42238435016e039c0c081b5033a3e34022801f0002342a00fc1ed00e210d40fd850f09fe00fc25f80e7036a07144e8834500ee0d0406a81d3003d01160228dd10b0e375a022c5810afe374a000c4a119d608a46e88dd5198e375c022832308ee02cc0df878d0002398c20c419d888e10d421e80e7042206741098d451aca08a46ac4213886a039c10e8212833b07b421a803f17ba07ec287819d097e039c0da81cb088e071405b89d11eaa09441a0821b0b3a1ac42ff8ad90dc5086e18886ae842710d42238d1e842307b421a803f17ba07ec237850f097e10f422381c5016e039c10982251ba237546e0821b1b1227447aa834504a23c841088dd6844b10d4073821d846a342a109c1ed086a00fc5ee81fb08de143c25f843d088e071405b80e71ac2358c6b28d59045235144e88f55068a09447908d67042311dc50740b7820a07b423480b703f106a650c81a911ed082604a843e840f286c50c914311ed08166a3910884070eac7a9420188d207e20e8c3d5095100fe0e8803e807300e401f414b829600fa0cec19d007d073e0e7803e835f06bc01f41fda42e00fa0e3c1c7007d07ee33c803e83f33bbc01f4183830600fa04ec09d007d05a60b4803e83eb123c01f41e3a00e00fa085c10b007d077671d803e81bb037401f40cd819a00fa0dbcfe5007d01d603a803e802b005401f41ab835600fa0d8ccd7007d066e0fa803e83333c4401f418d9b0a00fa0c5cb19007d06261cd803e82f73f0c01f417199d200fa029c053007d05b6908803e82d7411401f4163960e00fa0a8cac9007d04d67d4803e823b3eac01f41159fae00fa083cea3007d04162a3803e81ef157401f40f389b200fa078c4e7007d03b6296803e81d3152401f40e18dbe00fa06fc565007d03662b1803e8193158401f40ad8abe00fa050c531007d02660da80e70365024674f8e69054901a601f852d15f9015e347803e80a31a344f8400f807e1a7428183970396118400780571cb617fc3db8069012201445458af9040a178c4d3405181a61a742ff805080d30e5c0e586a107421a7c15082a71c8a3aba02bc1cb01e5014641987a31759003e01f800f0a16140c02b856508c2072c34e805103f21b8c42c804115c9015689f90ba80a300fc285850300ae15940e5922e801f00fc02b8461001e014421a80550192008c28583970a1e03b402784bb21c2073450a4055807e142c287850300ae1594028843d088e003c23081cb002e1a741ce913b00aa0c7486f86e32382054485f8eb080ab0c3424a813480a3015c44a8af114862e4c0c4818b157608dc10e8af51e0a2b82007c03f00ae22542308069001e0144550816d148629d406f8ae480a32bc40c88a42801f00fc02b889508c2072c00b83a1086a003c0288279007e118460840518d3a17fc57c895700aa041c550400f807e22542858503002e0e841d183970d3a143c0b68137228a008c3e1800f01ea07441408c07142a01440b1816b150901a601f805708c2072c281850f01322e5c550849900d1026600b83a10746142c281869d0a1e05b409b87c305021e8c57c405d82e6066a02bc057007e158c21c8445088629c411b8baa80af00fc2b183970d3a072c205803680a3051c55d403d8a2a121c0f1400d83620bea005c03f0a620f241ff803f00ae01441e4824b00160fac64c828e801700fc7fb8039022a0dec66b800d00a23b74005821506b600fc2e08ff7007222540e5803c80af00fc7fb8039022a0dec66b800d00a23b74005839d072e48d41a6835b15d1014601f8ff7007203c433281150016082c1ad837100ba003466b84e501b1003601f83c90a620ffc01f800b1fee00e4006800500ba016433280e109b219e2006c03f051e00fc00581151fee00e4006913b08e203dc07a8057042a0fac64d833d09be014202bc03f0a8e17042e184c280a300fc7fb803901d2225201ec0ad1429002e01f8ff700722254028800b022a00f2028c03f1fee00e402b811506ea02840288cd701322f440828e7902f23ef43324099807e3fdc01c8057022a0dd402883c90496047404c8d0e823b045400586e2820b33345918195031a2f62050c03f1fee00e444a800b00ae045466b835b06ea01cc50a810508be0282082c03f02f228541ba835b0ac605ec0b88cc480e7137c01f4051807e3fdc01c83c90a620144272835107fd014601f83c900e6015c08a8ff70072335c1b890d900a20d6c06c4073807e015c0398ff70072151c078802301c244d2078c03f07924002039c03f1fee00e41e48cd70a62350c5e2400b80ae002c01f8cd701e200fc4438ff700723bec03984df00a211fc33c40f1807e3fdc01c811506ea) (ReplayFast.packedGroup 6 0x1c08b80130022066400281cb019a006c3008027036500460028053000e000c0e580e90d3200441b78033005a045c009801b0366009c02a8719205a069c4454055800e014c008836f009700cc5ed402d885a014a008c0ad081900161b6840d015a014c1b681bb2096381c01881b901ea04ec24480ed02c200446b483bd15d60e3c84f8117011604541f281cb09221f0c0558e75010a034c016804b0009014e0038449000639a4029836d0ed612dc0fb4053800e11240018e6900a6045c0e5869900aa0f9c0ba824b1c7a094c51b805d012201042b681ff17e901560018699000e112473481170396034c02a8057008220cc61482231b21015e34c80d3030e36d202ac1cb01a604bc0b9818705a236ac60a822b1af9014e0018007022e11240e5840d06de0db47308f7f00a60f9c1f4801d025e05cc16880b880a7000c20681cb06da3dfc009816b08160e2c1de813d015617fc0698043837e219c09780411d1e313a013c053142a21645ed801d0f720164886812f0482067452b86252285006e0038003142a00ac07a817f00b22f6a003c003000e045c27f850701be1b0c0cc8a150b8e072c00d836f06da3dfc06a8433087603e40218473093606847c080270b32123402e8173043208bc0a18fbb1815010e2b8911e8037000c003811709fe141c06f86c3033228542e3801b077a35a434c802710b1006e00d81bb0ed2163c775401b800e141c0cc81cb0bfe045c0018013015628547bd84330036216400e825b018e00fe1688984800f000c0e5800707ca04541b681170372004c0b08d69081a427c1c783bd01560324056851510b200b473a808502b1009e00180130396010400e812f04820144011c3b916a5001e00d80230192006c01181cb004e17342b9803f1c7a3c5405681cb022e003c065851520b6113c0b180071612017a01fc003072a0e5c20083e9037606e407a817f019202b491140278396006c01181f301aa15b42b7858d0b1e045c00780c9015a00fc24a8003002638f401380cb0a2a416c227808302c60a8410440278186010c10a91a90131008e0e58117004e163c01f840b00460e2c37e8fba807f072c1f383e91f76034402f4027881a072c08b836f1e2a008c1f383e9017a03447d68208804710340e58f430876000c08b801306de05ac20580d507160ef40b682a301563eb408580410202302200dc5b30006072c09285cc800b006c0a44003800603740f6800501da022423484330876015402b86510315001608b80270006072c223800500460db41b780dd03da0414050811d077e06bc01c80e4804f000c0e5844700460dbc1b6803f000a2c242eb80dd15ce017c4d180b1004e3b2467a8101037a01045dc403f8b6e3c1410a91a9029500160e5800300460dbc1b6844703da2b9c002803f1f5a31e402f8f0509ed017e1048f43054900fe0e5800300460dbc2eb844701ba07b40a18a791e8600fc67a88331b1e36cc1118c26807f07b453c800306de0db42238ae7008202e2011c003088e07b40dd80230b6e00fc0178768807f000c01185b7088e204400180230b6e072c2238ae71c7e009c10940238006072c2e6858f03da111c0dc816501861da200dc0bf1065000e0f6806500e2000c01c811d225605ec0cf80e70036412c27b821e8007019406e81cb000602a40b280b68007019407380dd0242000420f81ed000606d401f8023023e04ea001c06501ce10f40f684a10302067c03d80410006017a090c001083e07b408280ed011211a427781fd033e275203dc07110b101960fc807b06de0194019836d008233545ef823719fd019603d836d03da0194224407b825604a40f681b902ca06ec07a8117001e0374573810503960544050811d077e00e40908e5b1d4201ec0ea83e70962112404a8f8b1779054607a8105027600c401784490962075a094c1ed037205940dd812902a108060c38c6282a311a4082826f00d21da2095c36f023f44740784119812a31da078c11701e208940e580d302c6025463140f18396061a044c0f10256026408c836f1c42022421e811f0402086c904815084370dbc1dd8a8102a335e48cf4119822e046407681cb036e3a0c371400399fa321467f800319f101164f68a0907a2011208cca1501da03c40e5812b0036089c0bb86990102007411087e5075608b40dd81b306aa04fc10d81510ece037c1eb80370a72046449d421b87561b0c5b9821b0ebd08b60788435018d089e09580f1039611ec1b586e3039e3882112cd7901a1087600e8caf1a5d086e38887ea81c31c2c44a405d83e6038402e421381a602540c38bc718f6089c63a410b82e6042a007c38f001d065e1f18147032d08460558101186507e608b885883af09bc5f941d38d3216e434a86590691047e076811f1ebd03567168e9706de0352085c83319ea37b205ecfef077a102c1c981d31aee18542c483e5081a0ddc7dd8117004e110c0eb90c71e8210ec21985751d0e042c0cc80530a0e19fc0fc825903420844419817310c2377c6b880bd043236d2108c041005624da0e9c3bd08160f942068fef06de225422181cb1e86431c2238433021605e41084027804e074a108c0ff00562e3a013c211077a045c1f38027049644b41098f0d22a9084e12583e7223a3c345d14211877a074c08b824b18f209e41cf8b0883a7045c06841c58d8a))) (q (q (ReplayFast.packedGroup 6 0x140e5886707c603a429c801a801b045c1f1800501d214e4006802f13f6005c0128ab0802f045c01789fb05a600340828a15219a0f8c002801301d214e446e8017004b1d7400dce0f03c204fc0004017822e0414009850b1ea608141d3825711a500360e58032800b072c002801f020a285401990cd13c1001600f8105142a00140198aa70fce1cd40704005822e006c00b810501d21a140028183069e05bc33982df06960fac0124005801a04fc00f8005210a00ce03389fa800b045c006813f0066041450a801f0a72143428586bb10b227ec44a8a1903d60b4c00289790e522722019c117003603a4069802583b2061c08c400d822e041450a86850036005c0748025001a034c0c38095006612b463e400d9eee0032019c11701d2034c0c3809518ad009600f8017020a285465081471129006e08b8017020a285407480d11d7631e44d88025006e0a6c734829f052e28e40e5803302ce3ddc04d800d03e2006a01bc117004a005c08280e913620d3c0e58033822e009408280e9136202c400f8017142a00cc01a889d007604bc9158cc2806b1b344fd4033965e1cd43f38380804b045c08280170d3203a44d880d100660fac0a28025054500ce08b8017020a1a6407480d10396049463c850d041a082c0278f1514ba3392012c11701d20344082869907d60a7c0e9401f81d224ea00bc0f701d200940828a15039602b444a80390066111c01a802b0176001c3e3801f028e32946548625002d00d601980e9020a0102019c1170072225405681cb01d200cc0128105142a00dc38d817913620cfc05380af003a087401a8049021900e608b8895015a072c0748033004a041450a8435006e26c405380391a5e0a640f34039822e2edc0864037912a027c0ae8037026e0c3406d40338396045c01280e90a1a142c1bd837900ea0f1409a8027006600e2012c025031e041407481cb015a10d40e7889502062c340308355020a28540748539000e065c00f4025831e02b40e58025112a027c01b876706f50096012818f09fa141c21d8495060e125a012c18f015a0094074810502f20cfc0228047092610b408b8895020a03a44d88a15039600dc0869055014e007401a80498fea128c0c88c88808f0414074871b0a0e07d40e580370ece2bcc33e4045808a009608280e909fa141c24b802508910116074810502f20cfc50a842d0439010e08b802d02e205dc770813100c62f4a020c1172276013201fc117042100e608b81c8806702d408b808e8023034c008403187d610ac736817507320bca017c1cb143100b60018894804f00a40a080cf1cd5009602d8edc803f06144a3401b9b2e077c6cf40178992288a002c36302a500060c98001037206cc1aa801b002e0c247c08f8d0066144c01784490ade0c7c001809d039604140c5813b024e044c01b8004803700040dc8355003600940fd84ff003e06da012c001004a10cc5ed4025803600040dc83551cc20cf40e3801f8d86001200dc001142a006c5ed8e6919b202ec11b8bd317c612945f2401b8866072c07740058006027400283d700363acc47b401b9032024c4064005800627ea000c071000602740c980e7036a040c00080050d8601840e5801f1412214c47782d10035007e00f88670047251c0e88904803f0b3c0d48819101a0bc4101401b811a1c348754015829e01dc632400180e2041c07481e9070e000405080391cb5000608a8193086a000425081cc800303a40e581150b4a2ea4001844701ce00143618a150002006c00a82cf012d00560c981810029006e00181cb022a219c0968044802b005421087770f1e02cc61140158092011c65a400580e2018400284350326000c50a81af0396001c4fd81a90219001e6978d25094a32b2002c1ed000206dc20f92208007064c00280710396001c433801b000604546b483bd105620cc069801f0029000e002800300e2001c0bb401b800a01c400380e71c7e20ac88e81cb00e2219c7ad807f1081005606881188023061c6814007800e000c002807101ce103450a81f30d86004c0e5916b015601e41de8e3f02c635a434c8041233e1664733832513e227b48a188e2800f0014037800700060014038801301ce00440448447002a04041de807d080900560088089000a039c20681f3039600542ff82751866009408840118022006c002800301ce103450a81f3039600547ce85ff0046381c3008c33004a314c62a81a5188900964ab8acd007d008e0f981cb0bfe000c34c8041189e313409785e300a10056002806b000601c4073840d142a07cc361801303960ef471f8d69041e46fc34c801480370014073800300e2004c08083bd1c7e1014078815680230014001807101ce103450a81f30d86004c0e5856d024a004402080c3002a04041de86670b2900566278c49188e04bc12080510452008a008c00501ce10340f981cb1ad2381c1de86011eb617fc223859c800f10f4002c12b00a6001c025800500061a6409580110332014c00381cb022e003c009801b038605c40b183e902b60554012821721963a2c7d78015052e3a1c0d18031074a06ec2018042803704ac00180071cd22854002869900a600cc00d80c9004e00b42cc80eb04621232016c05903c9009e0088199000a014c00181bb03661ce402c871902fe15b444580fd0b5d006e02980330006) (ReplayFast.packedGroup 5 0x2601a8000800f035c0fc40059e0607e2001c00501bd0006003893b03f2002c017800113f607cc1e08e2f1f8a26a2000c003000e00340fc80050006000400488f715621d743af8e0f0e2247cc8798a15141e11a40798ada8013001c49d4001800e24ec0fc81170006001c47b8895156200040af875c800707e40018895000e24ec0fc81170012002c728802f05a60f3482a869d000607040508e2f029a26a44f08019004e197400b89c8801327ec0fc80d70015001e007800b000e0054004801103360634009803e8023072c0084013800a1a740e1819b0b4a0fbc12581ef01f63cb40108bdf0026036467e4013830206540c88cf7190a0bfc0094015810207e2003c1cb03f20014005869d0226003c0e180df1a1202d403685a5031a0f2c0f7800703c603ec834848500e60052004c00b001e006c0cd81f9031a02c41f78895022a00242de8189003a22dc6fb82408037072c08b800f03b20042007c1dd001707e40e5800b112a000c103400d83f2072c011400b83f2072c50d801b003e002c06281b113f61b8c2ff879503b634e2005c1cb000a07e400d801f01420604007800b0dc6220c06f400b8396001408b80a1003207040bd811d077e0f9c202912d005232641d282ff1c8e39143e98139001619ec171803d092244ac0c590d9001a0cd4018401f943607e401785e3135241444bc80a3010e0cc200dc1cb040e07e200bc3a702d10056002839d2231004e1c480c0801b15a422440078226298a001c003035500160828a15039607e46e589e1022e004c07b80ad000a00b400180e907ca287c0038ebb18f2440c0718e650265001e0098007001a005c00a8117000a02b450f80f700063fbc00d913b02fa073c08e91448037001405683e501ee00b404f80ff0d76007419e811a802f004c07b81050f8e00ac0c1810e8027045c003800d01ee02b40028003020a03a4283871b02f226c419d8a1f008201a400a82a51c8a3adc5ed4007801a02b40028003020a03a4003871b02f20ce450f8edb008205ec009401581d2034c30d82008027045c0028003020a03a44d88bb708160ef4052400781ee02b40828005005a000c00380e30086000c1f28a1f08160efc09b4007822e003407b80ad000a000c08280e9088e10d4003802b0d321f1c19e83e5143e0d7c709816b217a048c00a400d815a1034002c01f022e216408b81cb000a034c07480d1005e0afc08b802f000a072c0748095030e26843668fd0800b045c08280050026072c50a850b07c6003442988670d9a433400b875d035a006c460880304ae2db4400401b822e003442981cb10ce1b3400b875d059e080a00bc117001a)) (q (ReplayFast.packedGroup 1 0x1c2c084872f141e1c443b380051391001e000802f0012001c0e240038006002e01781c50001000e089800314290026004802e8007000436180730005) (ReplayFast.packedGroup 0 0x10d86000c0038009005a002c0ee893b11ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26857 : (runProg 6 (evenMask 217) (s26857,get4 s26857 0) p26857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h39 h60 h80 h84 h88 h100 h102 h103 h104 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u20 := (R (R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103) u124 124)
  have u38 := (R (R (R (R (R Z5793 u39 39) u60 60) u102 102) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124) u127 127)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s26857 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4755,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z5736,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1639,(R Z6806 u88 88),Z1639,Z1639⟩,(R Z2786 u102 102)⟩,⟨⟨(R u65 Z233 65),Z4964,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1146,Z6076,Z1146,Z1146⟩,⟨Z2158,Z7177,Z2158,Z2158⟩,Z2997⟩,⟨⟨Z455,(R (R Z5180 u60 60) u124 124),Z455,Z455⟩,⟨Z1341,(R (R Z6346 u16 16) u80 80),Z1341,Z1341⟩,⟨(R u109 Z2315 109),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3337⟩,⟨⟨Z565,Z5495,Z565,Z565⟩,⟨(R u29 Z1474 29),Z6564,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2525 49),(R Z7576 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4802,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z994 20),(R (R Z5844 u60 60) u124 124),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z6868,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,Z2842⟩,⟨⟨Z287,Z5058,Z287,Z287⟩,⟨(R Z1195 u88 88),(R (R Z6176 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2189,(R (R Z7296 u16 16) u80 80),Z2189,Z2189⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z496,(R (R Z5239 u39 39) u103 103),Z496,Z496⟩,⟨Z1360,Z6408,Z1360,Z1360⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7457 u16 16) u80 80),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3451⟩,⟨⟨Z594,(R (R Z5539 u60 60) u124 124),Z594,Z594⟩,⟨(R u93 Z1497 93),Z6656,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2576 49),(R Z7642 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4835 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1010 20),(R (R Z5970 u16 16) u80 80),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u100 Z1860 100),(R Z6947 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u104 Z2874 104)⟩,⟨⟨Z331,(R (R Z5099 u60 60) u124 124),Z331,Z331⟩,⟨(R u20 Z1212 20),Z6244,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2240,Z7346,Z2240,Z2240⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z513,Z5296,Z513,Z513⟩,⟨Z1401,(R Z6452 u88 88),Z1401,Z1401⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7489 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3530⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5600 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),(R Z6736 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2616 113),Z7699,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3848⟩⟩,⟨⟨⟨Z141,(R (R Z4891 u60 60) u124 124),Z141,Z141⟩,⟨Z1114,Z6008,Z1114,Z1114⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z7077 u16 16) u80 80),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z2964⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5132,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u93 Z1293 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2275,(R (R Z7408 u16 16) u80 80),Z2275,Z2275⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z546,Z5450,Z546,Z546⟩,⟨(R u20 Z1424 20),Z6494,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u104 Z2475 104),Z7522,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3617⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6782 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u38 Z2742 38),Z7830,(R u38 Z2742 38),(R u38 Z2742 38)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z941 20),(R (R Z5747 u60 60) u124 124),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1655 u80 80),Z6815,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u63 Z2802 63)⟩,⟨⟨Z255,(R (R Z4988 u60 60) u124 124),Z255,Z255⟩,⟨Z1154,(R (R Z6110 u16 16) u80 80),Z1154,Z1154⟩,⟨Z2171,(R (R Z7193 u16 16) u80 80),Z2171,Z2171⟩,(R u63 Z3012 63)⟩,⟨⟨Z472,(R (R Z5190 u60 60) u124 124),Z472,Z472⟩,⟨Z1347,Z6358,Z1347,Z1347⟩,⟨(R u109 Z2319 109),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3382⟩,⟨⟨Z573,Z5515,Z573,Z573⟩,⟨(R u93 Z1485 93),Z6584,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2549 113),Z7599,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4809,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z998 20),(R (R Z5854 u60 60) u124 124),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u100 Z1800 100),Z6879,(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2849⟩,⟨⟨(R Z296 u102 102),Z5066,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1199 u88 88),Z6196,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2204,(R (R Z7303 u16 16) u80 80),Z2204,Z2204⟩,(R Z3182 u61 61)⟩,⟨⟨Z500,Z5252,Z500,Z500⟩,⟨Z1376,Z6416,Z1376,Z1376⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7469 u16 16) u80 80),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3456⟩,⟨⟨Z605,(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),Z605,Z605⟩,⟨(R u29 Z1502 29),Z6666,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2586 49),(R Z7673 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4845,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1065 u17 17),Z5980,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u100 Z1868 100),(R Z6971 u88 88),(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u104 Z2883 104)⟩,⟨⟨Z343,(R (R Z5107 u39 39) u103 103),Z343,Z343⟩,⟨Z1216,Z6254,Z1216,Z1216⟩,⟨Z2246,Z7377,Z2246,Z2246⟩,(R u63 Z3268 63)⟩,⟨⟨Z522,Z5308,Z522,Z522⟩,⟨Z1407,(R Z6466 u88 88),Z1407,Z1407⟩,⟨(R u109 Z2412 109),Z7495,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3564⟩,⟨⟨Z671,(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),Z671,Z671⟩,⟨(R u93 Z1534 93),Z6748,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2649 u36 36) u60 60),Z7718,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,Z3861⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4899,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1119,Z6020,Z1119,Z1119⟩,⟨(R u109 Z2110 109),(R (R Z7081 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2969 u60 60)⟩,⟨⟨Z380,Z5141,Z380,Z380⟩,⟨Z1310,(R (R Z6308 u16 16) u80 80),Z1310,Z1310⟩,⟨(R u100 Z2283 100),(R (R Z7412 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z551,Z5457,Z551,Z551⟩,⟨Z1440,Z6510,Z1440,Z1440⟩,⟨(R u49 Z2496 49),Z7537,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3632⟩,⟨⟨(R Z773 u80 80),(R (R Z5695 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u38 Z2751 38),Z7839,(R u38 Z2751 38),(R u38 Z2751 38)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4769,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5821 u39 39) u103 103),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1712,(R Z6823 u88 88),Z1712,Z1712⟩,Z2820⟩,⟨⟨Z264,(R (R Z5009 u60 60) u124 124),Z264,Z264⟩,⟨Z1169,(R Z6122 u88 88),Z1169,Z1169⟩,⟨Z2180,(R Z7227 u88 88),Z2180,Z2180⟩,Z3041⟩,⟨⟨Z479,(R (R Z5214 u39 39) u103 103),Z479,Z479⟩,⟨Z1352,Z6378,Z1352,Z1352⟩,⟨(R u109 Z2324 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3397⟩,⟨⟨Z580,Z5526,Z580,Z580⟩,⟨(R u93 Z1489 93),Z6630,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2553 113),Z7628,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4815,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1002 20),(R (R Z5863 u60 60) u124 124),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z6932 u16 16) u80 80),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z2858⟩,⟨⟨Z300,Z5071,Z300,Z300⟩,⟨Z1204,Z6212,Z1204,Z1204⟩,⟨Z2230,Z7313,Z2230,Z2230⟩,Z3199⟩,⟨⟨Z504,Z5264,Z504,Z504⟩,⟨Z1383,Z6428,Z1383,Z1383⟩,⟨(R u109 Z2359 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3463⟩,⟨⟨(R Z612 u80 80),Z5573,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z6688,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2602 113),(R Z7681 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4855,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z5988,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u38 Z1930 38),(R Z6981 u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z350 u103 103),Z5115,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u20 Z1220 20),Z6272,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R Z2264 u36 36),Z7395,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3278⟩,⟨⟨Z536,(R (R Z5428 u60 60) u124 124),Z536,Z536⟩,⟨Z1411,(R Z6476 u88 88),Z1411,Z1411⟩,⟨(R Z2456 u40 40),(R Z7505 u88 88),(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3575⟩,⟨⟨Z696,(R (R Z5644 u60 60) u124 124),Z696,Z696⟩,⟨(R u29 Z1554 29),Z6763,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2693 49),Z7735,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4915,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1131,Z6028,Z1131,Z1131⟩,⟨(R u109 Z2122 109),Z7089,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2979⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5146,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1327,(R (R Z6324 u16 16) u80 80),Z1327,Z1327⟩,⟨(R u45 Z2299 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3320⟩,⟨⟨Z557,Z5462,Z557,Z557⟩,⟨(R Z1460 u84 84),Z6528,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 Z2508 113),Z7562,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩,⟨⟨(R u20 Z894 20),(R (R Z5705 u60 60) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1604 u127 127),(R (R Z6792 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2769,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4781 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z990 20),(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6828 u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z276,(R (R Z5039 u60 60) u124 124),Z276,Z276⟩,⟨Z1187,Z6154,Z1187,Z1187⟩,⟨Z2185,Z7247,Z2185,Z2185⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z489,Z5223,Z489,Z489⟩,⟨Z1356,Z6400,Z1356,Z1356⟩,⟨(R u45 Z2330 45),(R (R Z7446 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3418⟩,⟨⟨(R Z588 u16 16),(R (R Z5534 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),Z6644,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2557 113),(R Z7636 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4824,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1006 20),Z5962,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z6943 u16 16) u80 80),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,Z2868⟩,⟨⟨Z314,(R (R Z5094 u39 39) u103 103),Z314,Z314⟩,⟨(R u20 Z1208 20),(R (R Z6234 u16 16) u80 80),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2236,(R Z7332 u88 88),Z2236,Z2236⟩,Z3209⟩,⟨⟨Z509,(R (R Z5288 u39 39) u103 103),Z509,Z509⟩,⟨Z1392,Z6442,Z1392,Z1392⟩,⟨Z2382,(R (R Z7482 u16 16) u80 80),Z2382,Z2382⟩,Z3512⟩,⟨⟨(R Z616 u80 80),Z5582,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1510 29),(R Z6719 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2612 113),(R Z7686 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4880 u39 39) u60 60) u103 103) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1101,Z5996,Z1101,Z1101⟩,⟨(R (R u38 Z1947 38) u40 40),Z7066,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,(R u113 Z2934 113)⟩,⟨⟨Z354,(R (R Z5124 u60 60) u124 124),Z354,Z354⟩,⟨(R u93 Z1281 93),Z6288,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2269,(R (R Z7402 u16 16) u80 80),Z2269,Z2269⟩,Z3304⟩,⟨⟨Z542,(R (R Z5440 u60 60) u124 124),Z542,Z542⟩,⟨(R u20 Z1415 20),(R Z6486 u88 88),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R Z2460 u16 16) u40 40),Z7513,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,Z3596⟩,⟨⟨(R Z719 u80 80),(R (R Z5655 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1564 29),Z6778,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2719 113),Z7785,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4955,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),Z6050,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2151,Z7122,Z2151,Z2151⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z5170 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1332,(R (R Z6332 u16 16) u80 80),Z1332,Z1332⟩,⟨(R u45 Z2310 45),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3326⟩,⟨⟨Z561,(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),Z561,Z561⟩,⟨(R (R Z1464 u84 84) u124 124),Z6546,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7572 u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3649⟩,⟨⟨Z926,(R (R Z5728 u39 39) u103 103),Z926,Z926⟩,⟨(R Z1629 u16 16),Z6799,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2778,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4756,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z933 u81 81) u84 84),Z5739,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1645,Z6807,Z1645,Z1645⟩,Z2787⟩,⟨⟨(R u65 Z239 65),Z4972,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1147 u88 88),Z6078,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2159,Z7181,Z2159,Z2159⟩,(R Z2998 u124 124)⟩,⟨⟨Z459,Z5181,Z459,Z459⟩,⟨Z1343,(R (R Z6348 u16 16) u80 80),Z1343,Z1343⟩,⟨(R u109 Z2316 109),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3339⟩,⟨⟨Z567,(R (R Z5496 u60 60) u124 124),Z567,Z567⟩,⟨(R u29 Z1477 29),Z6568,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2527 49),(R Z7577 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4805 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z995 20),(R (R Z5847 u60 60) u124 124),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z6873,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,Z2844⟩,⟨⟨Z290,Z5061,Z290,Z290⟩,⟨(R Z1196 u88 88),Z6178,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2197,(R (R Z7298 u16 16) u80 80),Z2197,Z2197⟩,Z3158⟩,⟨⟨Z497,(R (R Z5244 u60 60) u124 124),Z497,Z497⟩,⟨Z1368,Z6410,Z1368,Z1368⟩,⟨(R u45 Z2335 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3452⟩,⟨⟨Z595,(R (R Z5559 u39 39) u103 103),Z595,Z595⟩,⟨(R u93 Z1498 93),Z6658,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2577 49),(R Z7653 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4836,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1042,(R (R Z5972 u16 16) u80 80),Z1042,Z1042⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6953,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,Z2877⟩,⟨⟨Z332,Z5100,Z332,Z332⟩,⟨(R u20 Z1213 20),(R Z6246 u88 88),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2241,Z7351,Z2241,Z2241⟩,Z3264⟩,⟨⟨Z517,Z5299,Z517,Z517⟩,⟨Z1402,(R Z6456 u88 88),Z1402,Z1402⟩,⟨(R u45 Z2395 45),Z7490,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3531⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5602,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z6737,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2617 113),Z7703,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4894,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1116,Z6012,Z1116,Z1116⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z7078 u16 16) u80 80),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z2965⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z5135 u60 60) u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1304 u81 81),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u100 Z2277 100),(R (R Z7409 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z547,(R (R Z5451 u60 60) u124 124),Z547,Z547⟩,⟨Z1425,Z6496,Z1425,Z1425⟩,⟨(R u104 Z2478 104),Z7532,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3618⟩,⟨⟨(R Z748 u16 16),(R (R Z5685 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6784 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u38 Z2748 38),Z7832,(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R (R Z5750 u60 60) u124 124),Z979,Z979⟩,⟨(R (R Z1656 u80 80) u88 88),Z6816,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u63 Z2805 63)⟩,⟨⟨Z261,Z4991,Z261,Z261⟩,⟨Z1155,(R (R Z6112 u16 16) u80 80),Z1155,Z1155⟩,⟨Z2174,(R (R Z7195 u16 16) u80 80),Z2174,Z2174⟩,(R u63 Z3016 63)⟩,⟨⟨Z475,Z5208,Z475,Z475⟩,⟨Z1348,Z6362,Z1348,Z1348⟩,⟨(R u109 Z2320 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3385⟩,⟨⟨Z574,(R (R Z5518 u60 60) u124 124),Z574,Z574⟩,⟨(R u93 Z1486 93),Z6588,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2550 113),Z7603,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4810 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z999 20),(R (R Z5857 u60 60) u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6886 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2851⟩,⟨⟨(R Z297 u102 102),Z5067,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1200,Z6200,Z1200,Z1200⟩,⟨Z2205,(R (R Z7305 u16 16) u80 80),Z2205,Z2205⟩,(R Z3183 u61 61)⟩,⟨⟨Z501,Z5254,Z501,Z501⟩,⟨Z1380,Z6422,Z1380,Z1380⟩,⟨(R u45 Z2339 45),(R (R Z7470 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3458⟩,⟨⟨Z606,(R (R Z5564 u39 39) u103 103),Z606,Z606⟩,⟨(R u29 Z1503 29),Z6672,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2587 49),(R Z7674 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4846 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z5982 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R Z6976 u88 88),Z1871,Z1871⟩,(R Z2888 u88 88)⟩,⟨⟨Z347,Z5109,Z347,Z347⟩,⟨Z1217,Z6256,Z1217,Z1217⟩,⟨Z2249,Z7381,Z2249,Z2249⟩,(R u63 Z3272 63)⟩,⟨⟨Z524,(R (R Z5310 u60 60) u124 124),Z524,Z524⟩,⟨Z1408,(R Z6468 u88 88),Z1408,Z1408⟩,⟨(R u109 Z2421 109),Z7498,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3566⟩,⟨⟨(R Z693 u16 16),(R (R Z5635 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u100 Z2660 100),Z7722,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3866⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4901 u60 60) u124 124),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1120,Z6022,Z1120,Z1120⟩,⟨(R u109 Z2115 109),Z7082,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u104 Z383 104),Z5142,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1316,(R (R Z6310 u16 16) u80 80),Z1316,Z1316⟩,⟨(R u100 Z2286 100),(R (R Z7414 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R Z3316 u124 124)⟩,⟨⟨Z554,Z5458,Z554,Z554⟩,⟨Z1442,Z6512,Z1442,Z1442⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7550,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3633⟩,⟨⟨(R Z774 u80 80),(R (R Z5699 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u38 Z2754 38),Z7845,(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4770,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5824 u39 39) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u38 Z1729 38),(R Z6824 u88 88),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R u38 Z265 38),Z5010,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1171,Z6144,Z1171,Z1171⟩,⟨Z2182,(R Z7229 u88 88),Z2182,Z2182⟩,Z3045⟩,⟨⟨Z483,Z5218,Z483,Z483⟩,⟨Z1353,Z6386,Z1353,Z1353⟩,⟨(R u109 Z2326 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3399⟩,⟨⟨Z581,Z5528,Z581,Z581⟩,⟨(R u93 Z1490 93),Z6632,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2554 113),Z7630,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4818 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1003 20),(R (R Z5866 u60 60) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R Z2864 u40 40)⟩,⟨⟨Z302,Z5088,Z302,Z302⟩,⟨Z1205,Z6216,Z1205,Z1205⟩,⟨Z2231,Z7318,Z2231,Z2231⟩,Z3206⟩,⟨⟨Z506,(R (R Z5265 u60 60) u124 124),Z506,Z506⟩,⟨Z1388,Z6434,Z1388,Z1388⟩,⟨(R u109 Z2361 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3464⟩,⟨⟨(R Z613 u80 80),(R (R Z5574 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1507 29),Z6705,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2603 113),(R Z7682 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4856 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z5990,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u38 Z1931 38),Z6987,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z351 u103 103),(R (R Z5119 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1221,Z6276,Z1221,Z1221⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z7398 u16 16) u80 80),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3279⟩,⟨⟨Z538,(R (R Z5435 u39 39) u103 103),Z538,Z538⟩,⟨Z1412,(R Z6478 u88 88),Z1412,Z1412⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7506 u88 88),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3589⟩,⟨⟨Z714,(R (R Z5647 u60 60) u124 124),Z714,Z714⟩,⟨(R u29 Z1555 29),(R (R Z6764 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2708 113),Z7738,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3875⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4918 u60 60) u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1138,(R (R Z6042 u16 16) u80 80),Z1138,Z1138⟩,⟨(R Z2133 u97 97),(R Z7095 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2989⟩,⟨⟨(R u1 Z408 1),(R (R Z5165 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1328,(R (R Z6326 u16 16) u80 80),Z1328,Z1328⟩,⟨(R u45 Z2302 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3321⟩,⟨⟨Z558,(R (R Z5481 u39 39) u103 103),Z558,Z558⟩,⟨(R (R Z1461 u84 84) u124 124),Z6532,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u113 Z2511 113),Z7564,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3644⟩,⟨⟨Z900,(R (R Z5725 u39 39) u103 103),Z900,Z900⟩,⟨Z1606,Z6793,Z1606,Z1606⟩,Z2771,(R (R Z4743 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z991 20),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1753 100),Z6832,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z281,(R (R Z5044 u60 60) u124 124),Z281,Z281⟩,⟨Z1191,Z6156,Z1191,Z1191⟩,⟨Z2186,Z7277,Z2186,Z2186⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z491,(R (R Z5227 u39 39) u103 103),Z491,Z491⟩,⟨Z1357,(R Z6402 u88 88),Z1357,Z1357⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7451 u16 16) u80 80),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3427⟩,⟨⟨(R Z590 u16 16),Z5535,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1494 93),Z6648,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2558 113),(R Z7637 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4827,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1007 20),Z5964,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z6944 u16 16) u80 80),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R u104 Z2869 104)⟩,⟨⟨(R Z323 u39 39),Z5095,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1209,(R (R Z6236 u16 16) u80 80),Z1209,Z1209⟩,⟨Z2237,(R Z7336 u88 88),Z2237,Z2237⟩,(R u63 Z3216 63)⟩,⟨⟨Z510,(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),Z510,Z510⟩,⟨Z1394,Z6444,Z1394,Z1394⟩,⟨(R u45 Z2383 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3519⟩,⟨⟨(R Z617 u80 80),(R (R Z5584 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2613 113),(R Z7687 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4881 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,Z6002,Z1107,Z1107⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z7069 u16 16) u80 80),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,(R u113 Z2939 113)⟩,⟨⟨Z356,Z5127,Z356,Z356⟩,⟨(R u93 Z1286 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u100 Z2270 100),(R (R Z7404 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3305⟩,⟨⟨Z543,Z5441,Z543,Z543⟩,⟨Z1416,(R Z6488 u88 88),Z1416,Z1416⟩,⟨(R (R Z2461 u16 16) u40 40),Z7516,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,Z3613⟩,⟨⟨(R Z720 u80 80),(R (R Z5660 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2726 113),Z7794,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4958 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),Z6052,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2152,Z7124,Z2152,Z2152⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z5175 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1333,(R (R Z6338 u16 16) u80 80),Z1333,Z1333⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7425 u16 16) u80 80) u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3327⟩,⟨⟨Z562,(R (R Z5486 u39 39) u103 103),Z562,Z562⟩,⟨(R (R Z1465 u84 84) u124 124),Z6548,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2522,(R Z7573 u88 88),Z2522,Z2522⟩,Z3651⟩,⟨⟨Z927,(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),Z927,Z927⟩,⟨(R Z1630 u16 16),Z6800,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R Z2781 u102 102),Z4751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z934 u81 81),(R (R Z5740 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6811,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u63 Z2789 63)⟩,⟨⟨Z244,(R (R Z4976 u60 60) u124 124),Z244,Z244⟩,⟨Z1148,Z6084,Z1148,Z1148⟩,⟨Z2165,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2165,Z2165⟩,Z2999⟩,⟨⟨Z466,(R (R Z5187 u60 60) u124 124),Z466,Z466⟩,⟨Z1344,Z6350,Z1344,Z1344⟩,⟨(R u109 Z2317 109),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3352⟩,⟨⟨Z568,(R (R Z5503 u60 60) u124 124),Z568,Z568⟩,⟨(R (R u29 Z1483 29) u61 61),Z6578,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2528 49),Z7582,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4806,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z996 20),Z5848,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6874,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2845⟩,⟨⟨Z294,Z5062,Z294,Z294⟩,⟨(R Z1197 u88 88),Z6182,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2198,(R (R Z7300 u16 16) u80 80),Z2198,Z2198⟩,(R Z3180 u61 61)⟩,⟨⟨Z498,Z5245,Z498,Z498⟩,⟨Z1369,Z6412,Z1369,Z1369⟩,⟨(R u45 Z2336 45),(R (R Z7460 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3454⟩,⟨⟨Z599,(R (R Z5560 u39 39) u103 103),Z599,Z599⟩,⟨(R u93 Z1499 93),Z6660,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2578 49),(R Z7667 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4838,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),Z5974,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6954,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u104 Z2878 104)⟩,⟨⟨Z334,Z5103,Z334,Z334⟩,⟨(R u20 Z1214 20),(R Z6248 u88 88),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2242,Z7352,Z2242,Z2242⟩,(R u63 Z3266 63)⟩,⟨⟨Z518,(R (R Z5300 u60 60) u124 124),Z518,Z518⟩,⟨Z1404,(R Z6458 u88 88),Z1404,Z1404⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7492,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3533⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5605 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),Z6742,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2626,Z7716,Z2626,Z2626⟩,Z3854⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4895 u60 60) u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1117,Z6014,Z1117,Z1117⟩,⟨(R u104 (R (R Z2080 u102 102) u103 103) 104),(R (R Z7079 u16 16) u80 80),(R u104 (R (R Z2080 u102 102) u103 103) 104),(R u104 (R (R Z2080 u102 102) u103 103) 104)⟩,Z2966⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5136,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1307,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1307,Z1307⟩,⟨(R u100 Z2279 100),(R (R Z7410 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z548,Z5452,Z548,Z548⟩,⟨(R u20 Z1427 20),Z6500,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2484 u80 80),Z7533,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3619⟩,⟨⟨(R Z771 u80 80),(R (R Z5690 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2749,Z7833,Z2749,Z2749⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4765 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R Z5817 u39 39) u103 103),Z980,Z980⟩,⟨(R (R Z1657 u80 80) u88 88),Z6817,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u38 Z262 38),(R (R Z4999 u60 60) u124 124),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1158,Z6118,Z1158,Z1158⟩,⟨Z2175,(R (R Z7200 u16 16) u80 80),Z2175,Z2175⟩,(R u63 Z3018 63)⟩,⟨⟨Z477,Z5209,Z477,Z477⟩,⟨Z1349,Z6366,Z1349,Z1349⟩,⟨(R u109 Z2321 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3393⟩,⟨⟨Z575,Z5521,Z575,Z575⟩,⟨(R u93 Z1487 93),Z6592,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2551 113),Z7622,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1000 20),Z5858,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6887,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z2853⟩,⟨⟨(R Z298 u102 102),Z5069,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u20 Z1202 20),Z6208,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2209,(R (R Z7306 u16 16) u80 80),Z2209,Z2209⟩,Z3195⟩,⟨⟨Z502,(R (R Z5255 u60 60) u124 124),Z502,Z502⟩,⟨Z1381,Z6424,Z1381,Z1381⟩,⟨(R u109 Z2356 109),(R (R Z7472 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨Z607,Z5566,Z607,Z607⟩,⟨(R u29 Z1504 29),Z6676,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2589 49),(R Z7677 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4847,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R Z5984 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1917 109),(R Z6977 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z348 u103 103),(R (R Z5112 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u20 Z1218 20),Z6268,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2255,Z7382,Z2255,Z2255⟩,(R u63 Z3273 63)⟩,⟨⟨Z525,Z5420,Z525,Z525⟩,⟨Z1409,(R Z6470 u88 88),Z1409,Z1409⟩,⟨(R (R Z2433 u103 103) u127 127),Z7500,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3568⟩,⟨⟨(R Z694 u16 16),Z5639,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1536 93),Z6753,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7723,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3868⟩⟩,⟨⟨⟨Z178,Z4910,Z178,Z178⟩,⟨Z1121,Z6024,Z1121,Z1121⟩,⟨(R u109 Z2116 109),(R Z7083 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u104 Z386 104),Z5144,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1322,(R (R Z6316 u16 16) u80 80),Z1322,Z1322⟩,⟨(R Z2291 u124 124),(R (R Z7416 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3318⟩,⟨⟨Z555,Z5460,Z555,Z555⟩,⟨Z1445,Z6524,Z1445,Z1445⟩,⟨(R u113 Z2506 113),Z7552,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩,⟨⟨Z776,(R (R Z5702 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1591 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2762,Z7849,Z2762,Z2762⟩,Z4738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4772,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u38 Z1730 38),(R Z6825 u88 88),(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R Z2836 u103 103)⟩,⟨⟨(R u38 Z267 38),(R (R (R (R Z5033 u39 39) u60 60) u103 103) u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1173,Z6146,Z1173,Z1173⟩,⟨Z2183,Z7239,Z2183,Z2183⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z486,(R (R Z5219 u60 60) u124 124),Z486,Z486⟩,⟨Z1354,Z6394,Z1354,Z1354⟩,⟨(R u109 Z2328 109),(R (R Z7443 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3412⟩,⟨⟨Z585,(R (R Z5529 u60 60) u124 124),Z585,Z585⟩,⟨(R u93 Z1491 93),Z6636,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2555 113),(R Z7633 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3735⟩⟩,⟨⟨⟨Z87,Z4822,Z87,Z87⟩,⟨(R u20 Z1004 20),(R (R Z5869 u60 60) u124 124),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z6939 u16 16) u80 80),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R Z2866 u40 40)⟩,⟨⟨Z305,Z5090,Z305,Z305⟩,⟨(R u20 Z1206 20),Z6224,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2233,(R Z7320 u88 88),Z2233,Z2233⟩,Z3207⟩,⟨⟨Z507,Z5266,Z507,Z507⟩,⟨Z1389,Z6436,Z1389,Z1389⟩,⟨(R u109 Z2362 109),(R (R Z7478 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3465⟩,⟨⟨(R Z614 u80 80),(R (R Z5578 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1508 29),Z6708,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2604 113),(R Z7683 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4857,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u81 81),Z5992,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u38 Z1943 38),Z7028,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z352 u103 103),Z5120,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1254,Z6282,Z1254,Z1254⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R (R Z7399 u16 16) u80 80) u88 88),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,Z3280⟩,⟨⟨Z539,Z5437,Z539,Z539⟩,⟨Z1413,(R Z6480 u88 88),Z1413,Z1413⟩,⟨(R Z2458 u16 16),(R Z7507 u88 88),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3591⟩,⟨⟨Z715,Z5648,Z715,Z715⟩,⟨(R u29 Z1556 29),Z6768,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2713 113),Z7776,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3876⟩⟩,⟨⟨⟨Z194,(R (R Z4929 u39 39) u103 103),Z194,Z194⟩,⟨Z1139,(R (R Z6044 u16 16) u80 80),Z1139,Z1139⟩,⟨Z2136,Z7103,Z2136,Z2136⟩,Z2990⟩,⟨⟨(R u65 Z434 65),(R (R Z5166 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R (R Z6328 u16 16) u80 80),Z1329,Z1329⟩,⟨(R u45 Z2303 45),(R (R Z7422 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3323⟩,⟨⟨Z559,(R (R Z5482 u39 39) u103 103),Z559,Z559⟩,⟨(R Z1462 u124 124),Z6536,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2512 113),(R Z7567 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3645⟩,⟨⟨Z901,(R (R Z5726 u39 39) u103 103),Z901,Z901⟩,⟨(R Z1627 u16 16),(R Z6794 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2773,Z4744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z992 20),(R (R Z5840 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6833,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z2840⟩,⟨⟨Z284,(R (R Z5051 u60 60) u124 124),Z284,Z284⟩,⟨Z1192,Z6170,Z1192,Z1192⟩,⟨Z2187,(R (R Z7293 u16 16) u80 80),Z2187,Z2187⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z492,(R (R Z5232 u60 60) u124 124),Z492,Z492⟩,⟨Z1358,(R Z6404 u88 88),Z1358,Z1358⟩,⟨(R u45 Z2332 45),(R (R Z7454 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3430⟩,⟨⟨(R Z591 u16 16),Z5536,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),Z6650,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2574,(R Z7638 u88 88),Z2574,Z2574⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4830 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1008 20),Z5966,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z6945 u16 16) u80 80),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z2871⟩,⟨⟨Z328,Z5096,Z328,Z328⟩,⟨Z1210,Z6238,Z1210,Z1210⟩,⟨Z2238,(R Z7341 u88 88),Z2238,Z2238⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z511,(R (R Z5290 u39 39) u103 103),Z511,Z511⟩,⟨Z1395,Z6446,Z1395,Z1395⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7486 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3527⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5590 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z6734,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2614 113),Z7688,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4886 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,Z6004,Z1108,Z1108⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,Z2942⟩,⟨⟨Z359,(R (R Z5130 u39 39) u103 103),Z359,Z359⟩,⟨(R u93 Z1287 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2272,(R (R Z7405 u16 16) u80 80),Z2272,Z2272⟩,Z3306⟩,⟨⟨Z544,Z5443,Z544,Z544⟩,⟨(R u20 Z1418 20),(R Z6490 u88 88),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u104 Z2466 104),Z7517,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3614⟩,⟨⟨(R Z721 u80 80),Z5661,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6780 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2731,Z7821,Z2731,Z2731⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4960,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),(R Z6054 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2156,Z7141,Z2156,Z2156⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z447 65),Z5176,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,(R (R Z6342 u16 16) u80 80),Z1335,Z1335⟩,⟨(R u109 Z2313 109),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3330⟩,⟨⟨Z563,(R (R Z5491 u60 60) u124 124),Z563,Z563⟩,⟨(R u29 Z1468 29),Z6552,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2523 49),(R Z7574 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3672⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5730 u39 39) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1631 u16 16),Z6803,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R Z2783 u102 102),Z4753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4760 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R (R Z5744 u60 60) u124 124),Z936,Z936⟩,⟨(R Z1654 u88 88),Z6812,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u63 Z2796 63)⟩,⟨⟨Z247,Z4977,Z247,Z247⟩,⟨Z1151,Z6106,Z1151,Z1151⟩,⟨Z2166,(R (R Z7191 u16 16) u80 80),Z2166,Z2166⟩,(R u63 Z3011 63)⟩,⟨⟨Z471,Z5188,Z471,Z471⟩,⟨Z1345,(R Z6354 u88 88),Z1345,Z1345⟩,⟨(R u109 Z2318 109),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3359⟩,⟨⟨Z569,(R (R Z5506 u60 60) u124 124),Z569,Z569⟩,⟨(R u93 Z1484 93),Z6580,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2530 49),Z7587,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4808,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z997 20),(R (R Z5850 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1799 100),Z6878,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2847⟩,⟨⟨(R Z295 u102 102),(R (R Z5065 u39 39) u103 103),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1198 u88 88),(R Z6186 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2199,(R (R Z7301 u16 16) u80 80),Z2199,Z2199⟩,(R Z3181 u61 61)⟩,⟨⟨Z499,Z5247,Z499,Z499⟩,⟨Z1370,Z6414,Z1370,Z1370⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R Z7468 u16 16) u80 80),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3455⟩,⟨⟨Z601,(R (R Z5562 u39 39) u103 103),Z601,Z601⟩,⟨(R u29 Z1501 29),Z6664,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2579 49),(R Z7671 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4841 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1051 29),Z5978,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6959 u88 88),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R u104 Z2880 104)⟩,⟨⟨Z340,Z5104,Z340,Z340⟩,⟨Z1215,Z6252,Z1215,Z1215⟩,⟨Z2243,Z7364,Z2243,Z2243⟩,(R u63 Z3267 63)⟩,⟨⟨Z519,(R (R Z5307 u60 60) u124 124),Z519,Z519⟩,⟨Z1406,(R Z6460 u88 88),Z1406,Z1406⟩,⟨(R u109 Z2409 109),Z7494,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3540⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5626 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),Z6744,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2628,Z7717,Z2628,Z2628⟩,Z3855⟩⟩,⟨⟨⟨Z172,(R (R Z4898 u60 60) u124 124),Z172,Z172⟩,⟨Z1118,Z6016,Z1118,Z1118⟩,⟨(R u45 Z2084 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2967 u60 60)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5140 u39 39) u103 103),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1309,(R (R Z6306 u16 16) u80 80),Z1309,Z1309⟩,⟨Z2281,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2281,Z2281⟩,(R Z3314 u127 127)⟩,⟨⟨Z550,(R (R Z5456 u39 39) u103 103),Z550,Z550⟩,⟨(R u20 Z1430 20),Z6508,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u49 Z2492 49),Z7536,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3620⟩,⟨⟨(R Z772 u80 80),Z5694,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u38 Z2750 38),Z7836,(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4766,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6822 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2817⟩,⟨⟨(R u38 Z263 38),Z5000,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1167,Z6120,Z1167,Z1167⟩,⟨Z2178,(R (R Z7201 u16 16) u80 80),Z2178,Z2178⟩,(R Z3023 u60 60)⟩,⟨⟨Z478,Z5211,Z478,Z478⟩,⟨Z1350,Z6374,Z1350,Z1350⟩,⟨(R u109 Z2323 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3395⟩,⟨⟨Z579,(R (R Z5524 u39 39) u103 103),Z579,Z579⟩,⟨(R u93 Z1488 93),Z6596,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2552 113),Z7627,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4814,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1001 20),(R (R Z5860 u60 60) u124 124),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u100 Z1847 100),(R Z6889 u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2855⟩,⟨⟨(R Z299 u102 102),(R (R Z5070 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1203,Z6210,Z1203,Z1203⟩,⟨Z2212,Z7311,Z2212,Z2212⟩,Z3197⟩,⟨⟨Z503,Z5256,Z503,Z503⟩,⟨Z1382,Z6426,Z1382,Z1382⟩,⟨(R u109 Z2358 109),(R (R Z7473 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3462⟩,⟨⟨Z611,(R (R Z5569 u60 60) u124 124),Z611,Z611⟩,⟨(R u29 Z1505 29),Z6680,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2591 49),(R Z7678 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4852,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z5986,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),(R Z6980 u88 88),(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z349 u103 103),Z5113,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u20 Z1219 20),Z6270,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R (R Z2263 u36 36) u60 60),Z7386,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,(R u63 Z3274 63)⟩,⟨⟨Z531,(R (R Z5423 u39 39) u103 103),Z531,Z531⟩,⟨Z1410,(R Z6472 u88 88),Z1410,Z1410⟩,⟨Z2435,(R Z7501 u88 88),Z2435,Z2435⟩,Z3572⟩,⟨⟨(R Z695 u16 16),(R (R Z5640 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1553,Z6757,Z1553,Z1553⟩,⟨(R u49 Z2682 49),Z7730,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4913 u39 39) u103 103),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1128,Z6026,Z1128,Z1128⟩,⟨(R u109 Z2121 109),Z7084,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2978⟩,⟨⟨(R u104 Z392 104),(R (R Z5145 u60 60) u124 124),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1323,(R (R Z6321 u16 16) u80 80),Z1323,Z1323⟩,⟨(R u45 Z2297 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3319⟩,⟨⟨Z556,(R (R Z5461 u60 60) u124 124),Z556,Z556⟩,⟨Z1451,Z6526,Z1451,Z1451⟩,⟨(R u113 Z2507 113),Z7557,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩,⟨⟨Z883,Z5703,Z883,Z883⟩,⟨(R u93 Z1593 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2764,Z4739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z988 u81 81),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u38 Z1731 38),(R Z6826 u88 88),(R u38 Z1731 38),(R u38 Z1731 38)⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z275,Z5036,Z275,Z275⟩,⟨Z1186,Z6152,Z1186,Z1186⟩,⟨Z2184,Z7241,Z2184,Z2184⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z488,Z5220,Z488,Z488⟩,⟨Z1355,Z6398,Z1355,Z1355⟩,⟨Z2329,(R (R Z7444 u16 16) u80 80),Z2329,Z2329⟩,Z3417⟩,⟨⟨(R Z586 u16 16),Z5530,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1492 93),Z6640,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2556 113),(R Z7634 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩⟩,⟨⟨⟨Z88,(R (R Z4823 u60 60) u124 124),Z88,Z88⟩,⟨(R u20 Z1005 20),Z5954,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u100 Z1854 100),(R (R Z6941 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2867⟩,⟨⟨Z308,Z5091,Z308,Z308⟩,⟨(R u20 Z1207 20),Z6232,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2235,Z7330,Z2235,Z2235⟩,Z3208⟩,⟨⟨Z508,(R (R Z5286 u39 39) u103 103),Z508,Z508⟩,⟨Z1391,Z6440,Z1391,Z1391⟩,⟨(R u109 Z2365 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3467⟩,⟨⟨Z615,(R (R Z5581 u60 60) u124 124),Z615,Z615⟩,⟨(R u29 Z1509 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2605 113),(R Z7684 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4879 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z5994,Z1095,Z1095⟩,⟨(R (R u38 Z1946 38) u40 40),Z7064,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,(R u113 Z2933 113)⟩,⟨⟨Z353,Z5121,Z353,Z353⟩,⟨(R u29 Z1255 29),Z6284,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z7400 u16 16) u80 80),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3284⟩,⟨⟨Z541,Z5439,Z541,Z541⟩,⟨Z1414,(R Z6484 u88 88),Z1414,Z1414⟩,⟨(R (R Z2459 u16 16) u40 40),(R Z7509 u88 88),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,Z3595⟩,⟨⟨(R Z718 u80 80),(R (R Z5650 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6772,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2714 113),Z7784,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4934 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,Z6046,Z1140,Z1140⟩,⟨Z2150,(R Z7114 u88 88),Z2150,Z2150⟩,Z2991⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,(R (R Z6330 u16 16) u80 80),Z1330,Z1330⟩,⟨(R u45 Z2306 45),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3325⟩,⟨⟨Z560,(R (R Z5484 u39 39) u103 103),Z560,Z560⟩,⟨(R (R Z1463 u84 84) u124 124),Z6544,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u113 Z2515 113),(R Z7571 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3647⟩,⟨⟨Z903,(R (R Z5727 u39 39) u103 103),Z903,Z903⟩,⟨Z1628,Z6795,Z1628,Z1628⟩,Z2775,(R (R Z4748 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z61,Z4801,Z61,Z61⟩,⟨(R u20 Z993 20),Z5841,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1765,Z6838,Z1765,Z1765⟩,Z2841⟩,⟨⟨Z285,(R (R Z5054 u60 60) u124 124),Z285,Z285⟩,⟨Z1193,(R (R Z6174 u16 16) u80 80),Z1193,Z1193⟩,⟨Z2188,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2188,Z2188⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z495,Z5236,Z495,Z495⟩,⟨Z1359,Z6406,Z1359,Z1359⟩,⟨(R u45 Z2333 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3434⟩,⟨⟨Z593,Z5538,Z593,Z593⟩,⟨(R u93 Z1496 93),Z6652,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2575,(R Z7641 u88 88),Z2575,Z2575⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4831,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1009 20),Z5968,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u100 Z1858 100),Z6946,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u104 Z2872 104)⟩,⟨⟨Z329,Z5098,Z329,Z329⟩,⟨Z1211,Z6242,Z1211,Z1211⟩,⟨Z2239,Z7344,Z2239,Z2239⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z512,(R (R Z5295 u60 60) u124 124),Z512,Z512⟩,⟨Z1396,(R Z6450 u88 88),Z1396,Z1396⟩,⟨(R u45 Z2386 45),(R (R Z7487 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3528⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5595 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z6735,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2615 113),Z7698,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3843⟩⟩,⟨⟨⟨Z139,Z4887,Z139,Z139⟩,⟨Z1111,Z6006,Z1111,Z1111⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z7075 u16 16) u80 80),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z2946⟩,⟨⟨Z365,Z5131,Z365,Z365⟩,⟨(R u93 Z1292 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u100 Z2273 100),(R (R Z7406 u16 16) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3310⟩,⟨⟨Z545,(R (R Z5446 u39 39) u103 103),Z545,Z545⟩,⟨Z1419,(R Z6492 u88 88),Z1419,Z1419⟩,⟨(R u104 Z2469 104),Z7521,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3615⟩,⟨⟨Z722,(R (R Z5681 u39 39) u103 103),Z722,Z722⟩,⟨(R u29 Z1567 29),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2734,Z7828,Z2734,Z2734⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4963 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),Z6058,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2157,(R (R Z7173 u16 16) u80 80),Z2157,Z2157⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z452 65),Z5179,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1336,(R (R Z6344 u16 16) u80 80),Z1336,Z1336⟩,⟨(R u109 Z2314 109),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3331⟩,⟨⟨Z564,Z5492,Z564,Z564⟩,⟨(R u29 Z1470 29),Z6560,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2524 49),(R Z7575 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3675⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5735 u60 60) u124 124),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1632 u16 16),Z6805,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R Z2784 u102 102),Z4754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26857 ok26857)
