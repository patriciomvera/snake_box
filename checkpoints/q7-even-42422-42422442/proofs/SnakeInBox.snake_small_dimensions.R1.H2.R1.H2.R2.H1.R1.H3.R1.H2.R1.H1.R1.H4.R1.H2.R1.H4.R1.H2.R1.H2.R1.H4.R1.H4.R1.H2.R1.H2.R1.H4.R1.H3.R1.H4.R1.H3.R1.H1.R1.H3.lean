import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s28543 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 138549740724348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 65424767508519) (lf 8264961087021922041886) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 963870381587464246) (lf 761939) (lf 761939)) (node (lf 135805189939383) (lf 118753162035208) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 98966046916740) (lf 1144019869408149568) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953559221) (lf 918834390816620598) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 9298122895628379537484) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 8781478923887937257494) (lf 3547567) (lf 3547567))) (node (node (lf 1843393) (lf 7526983236581629083676) (lf 1843393) (lf 1843393)) (node (lf 1646665) (lf 9298023798844391161900) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 882786895388696596) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211591) (lf 1062968266563715152) (lf 3211591) (lf 3211591))) (node (node (lf 1433647) (lf 9298059818845317169180) (lf 1433647) (lf 1433647)) (node (lf 15973728458) (lf 9298167915131978907694) (lf 15973728458) (lf 15973728458)) (node (lf 16040911023) (lf 1130534361642156102) (lf 16040911023) (lf 16040911023)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 864786790463569966) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651826838) (lf 9298059819944828796958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 7896107289032050409536) (lf 2056415) (lf 2056415)) (node (lf 135255501242552) (lf 1062950674377408524) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 118209782210711) (lf 1008918473160097859) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 963880282695057480) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 1144052852273938516) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 747687703466000420) (lf 3490077) (lf 3490077))) (node (node (lf 8412526040113757855906) (lf 1134999475544096796) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 9371909854331165917228) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 1130512368188047382) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539285)) (node (node (lf 16174669993) (lf 8855446047466539712540) (lf 16174669993) (lf 16174669993)) (node (lf 64327403610181) (lf 864790090139303988) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194345) (lf 1130533264412213352) (lf 16175194345) (lf 16175194345)) (lf 85767544659996))) (node (node (node (lf 2617368583) (lf 1135006073083625524) (lf 2617368583) (lf 2617368583)) (node (lf 499755) (lf 8855446048566051340318) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 8265105220901695832128) (lf 6241755165) (lf 6241755165)) (node (lf 9335178535360133824700) (lf 8559964871516177481748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1261056275651919880) (lf 1008923970718318659) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1581245) (lf 1008923975550238806) (lf 1581245) (lf 1581245)) (node (lf 16443580645) (lf 138001057775624) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 8560172056890246201400) (lf 3326247) (lf 3326247))) (node (node (lf 128104447402149) (lf 783712102706954268) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 7527091332868290822190) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 137999850012710) (lf 132507057873069) (lf 132507057873069)) (lf 3514795)) (node (node (lf 16308936883) (lf 1134999475678314526) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 963869282075836468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724904574675183108148) (lf 891794094777597960) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 819741998096760862))) (node (node (node (lf 1543675923) (lf 918839888039215168) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 95668786593838) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 1135017065582329928) (lf 1843423) (lf 1843423)) (node (lf 8523620417) (lf 1044916484390387732) (lf 8523620417) (lf 8523620417))) (node (node (lf 12684861589) (lf 1135039058432458864) (lf 12684861589) (lf 12684861589)) (node (lf 112713432342661) (lf 7527082324569524437036) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 118757658394636) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 972885277557784644) (lf 3391803) (lf 3391803))) (node (node (lf 15772016811) (lf 8264961085922410414108) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 8265042160611307880494) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 1130534360702631992) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309941)) (node (node (lf 134702322573461) (lf 9297942726354516951070) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 7896071254737473241142) (lf 1777753) (lf 1777753)) (node (lf 13798732086116386390070) (lf 891803990382395400) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 95668787241006)))) (node (node (node (node (lf 1335429) (lf 864785697394393132) (lf 1335429) (lf 1335429)) (node (lf 93696104730989123407855638) (lf 7527136360068471586846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 1144014369366638646) (lf 778315) (lf 778315)) (node (lf 16577896633) (lf 1044953867785797640) (lf 16577896633) (lf 16577896633))) (node (node (lf 3691175955) (lf 918844288233209928) (lf 3691175955) (lf 3691175955)) (node (lf 16980091061) (lf 1080963977402253366) (lf 16980091061) (lf 16980091061)) (node (lf 843843) (lf 9371954907919625748556) (lf 843843) (lf 843843)) (node (lf 3293449) (lf 7969885235038023893014) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 8855148809891132719132) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 9371846803936382615596) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551800392) (lf 972862741596012564) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3457353) (lf 8707908156658962727000) (lf 3457353) (lf 3457353))) (node (node (lf 11142328850567594852390) (lf 8855355975473992138780) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843418185) (lf 9372080992216517935150) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 138004279394384) (lf 62129856946281) (lf 62129856946281)) (lf 734173611149213724))) (node (node (node (lf 4630618117) (lf 1080959579020197934) (lf 4630618117) (lf 4630618117)) (node (lf 3825655861) (lf 8265060166213724373022) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 9371846814931498893376) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 1044953867785797644) (lf 2072827) (lf 2072827))) (node (node (lf 963870385950048390) (lf 1135019264605519939) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575607) (lf 1144024267790205000) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 9298239994716249522262) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 972867685371740196) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 6715389547731715719196) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 9298239971626505338924) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 1130531059885998102) (lf 15906726059) (lf 15906726059)) (lf 3490135)) (node (node (lf 16174653609) (lf 9372026939125384740892) (lf 16174653609) (lf 16174653609)) (node (lf 102762974726248130400632900) (lf 9298023803242437673012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 1071986464089030764) (lf 16577896691) (lf 16577896691)) (lf 1008892084880957468))) (node (node (node (lf 11208417415) (lf 864791194952532022) (lf 11208417415) (lf 11208417415)) (node (lf 1007679) (lf 9372026940224896368670) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 8855446067257749012544) (lf 15101304989) (lf 15101304989)) (node (lf 8523800639) (lf 7969732111551181389844) (lf 8523800639) (lf 8523800639))) (node (node (lf 237595) (lf 1135024764781297750) (lf 237595) (lf 237595)) (node (lf 614467) (lf 1080987067146436704) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 138003205521416) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 972878680488017976) (lf 3408175) (lf 3408175))) (node (node (lf 12416524453) (lf 9371729701549977747484) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 8855256906177794457646) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 1130533259983028262) (lf 139104396091621) (lf 139104396091621)) (lf 3178857)) (node (node (lf 1482805) (lf 7084324430306089467934) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 8855401024664405458996) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 1062930883167813640) (lf 139104664576181) (lf 139104664576181)) (lf 900806791725080606))) (node (node (node (lf 12013723795) (lf 963875884313002048) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150015983770) (lf 1135002774884286510) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 9371909869724328706120) (lf 14967038111) (lf 14967038111)) (node (lf 7584096321) (lf 9002983966861419020308) (lf 7584096321) (lf 7584096321))) (node (node (lf 10551960982613777399830) (lf 1144046255204073539) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026930679425286276) (lf 9371756731943835041836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 138004547862540) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 8707836088069808390212) (lf 3375425) (lf 3375425))) (node (node (lf 59926403915789) (lf 7379562406379015110684) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 8265060175009817395246) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735787) (lf 138001863278660) (lf 140203907735787) (lf 140203907735787)) (lf 3342711)) (node (node (lf 134702859460773) (lf 7527082316872943042590) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348809) (lf 9371810780636921724982) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880247) (lf 101160438923272) (lf 16577880247) (lf 16577880247)) (lf 105564391104576)))) (node (node (node (node (lf 1335431) (lf 963864884029186092) (lf 1335431) (lf 1335431)) (node (lf 135802102669479) (lf 8855301933377975222302) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608356753915930) (lf 8855446061760190873654) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443580633) (lf 1099008059235991560) (lf 16443580633) (lf 16443580633))) (node (node (lf 3691175943) (lf 1008916274136809539) (lf 3691175943) (lf 3691175943)) (node (lf 9298023808193998979228) (lf 105564391243840) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990885) (lf 1080981565829988436) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 1044917583902015510) (lf 3375385) (lf 3375385))) (node (node (lf 1351717) (lf 810740302372831260) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 9371864818334892130348) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257865) (lf 1062934734143586324) (lf 15638257865) (lf 15638257865)) (node (lf 3457357) (lf 9076897092324469669996) (lf 3457357) (lf 3457357))) (node (node (lf 12819226791) (lf 1008892084881096732) (lf 12819226791) (lf 12819226791)) (node (lf 1513271052884082760) (lf 819754093865517108) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7584211025) (lf 138005084799056) (lf 7584211025) (lf 7584211025)) (lf 810737553593761820))) (node (node (node (lf 11074183301) (lf 900818892459933748) (lf 11074183301) (lf 11074183301)) (node (lf 12416639157) (lf 1008893184392724510) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 8855355995265201438784) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 90165322481678) (lf 2072701) (lf 2072701))) (node (node (lf 5972877333) (lf 123151745450051) (lf 5972877333) (lf 5972877333)) (node (lf 17114325175) (lf 1080976072030158924) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 9372026976508780085344) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 1098968476817162276) (lf 3178789) (lf 3178789))) (node (node (lf 100617059360903) (lf 774704903452196892) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906183) (lf 7527082325669036064814) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 1130537656955863062) (lf 1941613) (lf 1941613)) (lf 3440987)) (node (node (lf 1974441) (lf 810740302507048990) (lf 1974441) (lf 1974441)) (node (lf 102762974726246480931749908) (lf 8265042163909842763828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880243) (lf 1130537662861443182) (lf 16577880243) (lf 16577880243)) (lf 1134996726765027356))) (node (node (node (lf 4899020805) (lf 1008906378532118582) (lf 4899020805) (lf 4899020805)) (node (lf 1548467) (lf 94569274966060) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 9372026958916594040896) (lf 1826911) (lf 1826911)) (node (lf 1148555360443547838) (lf 9002839851673342902292) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1269907) (lf 1080987063388209219) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 1144046258022760560) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 138004682096648) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 8707836081472738623544) (lf 3424565) (lf 3424565))) (node (node (lf 1400875) (lf 7527082315773431414812) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 7527136368864564609070) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590605) (lf 1130511270958104632) (lf 139104127590605) (lf 139104127590605)) (lf 3309929)) (node (node (lf 64324987412517) (lf 8855211861385427648542) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976533143) (lf 9298167918430513791028) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461493) (lf 828744798566531080) (lf 139104664461493) (lf 139104664461493)) (lf 963857187447791646))) (node (node (node (lf 3557007381) (lf 1008911876090257472) (lf 3557007381) (lf 3557007381)) (node (lf 4362575901) (lf 918833291304992820) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 9298239987019668127816) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 8707601875600417259542) (lf 3195139) (lf 3195139))) (node (node (lf 1302685) (lf 1144052856904466556) (lf 1302685) (lf 1302685)) (node (lf 12027664485213765386246) (lf 8855256905078282829868) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577847527) (lf 16844980238) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 9076861041537218084932) (lf 3522881) (lf 3522881))) (node (node (lf 11068532865973856059404) (lf 8265006121918684200988) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 129756131049668) (lf 1008901980485746734) (lf 129756131049668) (lf 129756131049668)) (node (lf 17114734831) (lf 1130533261996294212) (lf 17114734831) (lf 17114734831)) (lf 3375485)) (node (node (lf 9002857885867424759956) (lf 8855247890182446678046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 8855337975369133785142) (lf 6510288981) (lf 6510288981)) (node (lf 16577781975) (lf 107757508788232) (lf 16577781975) (lf 16577781975)) (lf 112161461657676)))) (node (node (node (node (lf 1597587) (lf 1080958479508570156) (lf 1597587) (lf 1597587)) (node (lf 7010591510958326464662) (lf 900806792530427934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 9372026953419035902006) (lf 2056413) (lf 2056413)) (node (lf 135256306680024) (lf 828744798566531084) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 100615985488019) (lf 1144024264971190339) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592287) (lf 1135012670488936512) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 1135030259721961556) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 8707836062781040951318) (lf 3375389) (lf 3375389))) (node (node (lf 125905692598437) (lf 92369446404124) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 1144008871808499756) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241449) (lf 1130538756333289492) (lf 15638241449) (lf 15638241449)) (lf 3391829)) (node (node (lf 12953444525) (lf 8265105201110486532124) (lf 12953444525) (lf 12953444525)) (node (lf 16309215443) (lf 9297978767246163886132) (lf 16309215443) (lf 16309215443)) (node (lf 7584161873) (lf 1130534362850115672) (lf 7584161873) (lf 7584161873)) (lf 864776894858919964))) (node (node (node (lf 1006706695) (lf 963869282075697204) (lf 1006706695) (lf 1006706695)) (node (lf 12416622761) (lf 8265105202209998159902) (lf 12416622761) (lf 12416622761)) (node (lf 6241820749) (lf 1008911876090396736) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703836) (lf 7231799298206673846292) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825377289) (lf 138549404860500) (lf 3825377289) (lf 3825377289)) (node (lf 9371810785588483047582) (lf 123156577386580) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 16844439560) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 8707691956389057855526) (lf 3211559) (lf 3211559))) (node (node (lf 8486285992611741450374) (lf 9297933718055750565916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127556839325892) (lf 9297969756748374245422) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129722466349) (lf 1062939682415673380) (lf 62129722466349) (lf 62129722466349)) (lf 3408225)) (node (node (lf 3691421747) (lf 918826693564137502) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 8265060178308352278580) (lf 48934106488855) (lf 48934106488855)) (node (lf 64329148440629) (lf 82464848576520) (lf 64329148440629) (lf 64329148440629)) (lf 774706001822973982))) (node (node (node (lf 24740957888523) (lf 1135007172595253302) (lf 24740957888523) (lf 24740957888523)) (node (lf 1564851) (lf 1144008874627416108) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 8855355999663247949896) (lf 8523604055) (lf 8523604055)) (node (lf 8523849825) (lf 7969876226739257507860) (lf 8523849825) (lf 8523849825))) (node (node (lf 10478164980977407000588) (lf 1135030264486920288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412128261) (lf 8855220876281263800364) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986815079) (lf 138001057775628) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 9076861034940148318264) (lf 3424567) (lf 3424567))) (node (node (lf 11745468587) (lf 9371756723147742019612) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 8855301942174068244526) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167116) (lf 1130531062167699512) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3457393)) (node (node (lf 64324987297813) (lf 783713202218582046) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 9372080995515052818484) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975162455) (lf 1044917583901540360) (lf 69826975162455) (lf 69826975162455)) (lf 1134996726899245086))) (node (node (node (lf 46732801187861) (lf 1080969471201927232) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 1080962877890625588) (lf 8389107765) (lf 8389107765)) (node (lf 6510288977) (lf 1008918473160163404) (lf 6510288977) (lf 6510288977)) (node (lf 3326211) (lf 8707610882799672016918) (lf 3326211) (lf 3326211))) (node (node (lf 1843359) (lf 6641539521041959993372) (lf 1843359) (lf 1843359)) (node (lf 15503794375) (lf 864785692092792876) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 1130485979774369812) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 8560262136579375169606) (lf 3227973) (lf 3227973))) (node (node (lf 12684992677) (lf 900805693018800156) (lf 12684992677) (lf 12684992677)) (node (lf 16040681671) (lf 8855401021365870575662) (lf 16040681671) (lf 16040681671)) (node (lf 140203773485231) (lf 1130522267014070342) (lf 140203773485231) (lf 140203773485231)) (lf 3506557)) (node (node (lf 1499191) (lf 7379517371482252951582) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 8265060179407863906358) (lf 15101272279) (lf 15101272279)) (node (lf 140204310421687) (lf 108857020432392) (lf 140204310421687) (lf 140204310421687)) (lf 123156577935456))))) (node (node (node (node (node (lf 1106053) (lf 138549740404803) (lf 1106053) (lf 1106053)) (node (lf 30239992635415) (lf 8855256897381701435422) (lf 30239992635415) (lf 30239992635415)) (node (lf 761931) (lf 1008906378532257846) (lf 761931) (lf 761931)) (node (lf 9372058511608756486326) (lf 127550328799240) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 810733704834072708) (lf 1144019866924638272) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980123837) (lf 100066833104950) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 9371909871923351961676) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 7969876227838769135638) (lf 3178761) (lf 3178761))) (node (node (lf 123158188507292) (lf 711654508668895260) (lf 123158188507292) (lf 123158188507292)) (node (lf 44535120453701) (lf 9371810775139363586092) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621357445551800420) (lf 1130512368053829652) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227975) (lf 1098997064119550032) (lf 3227975) (lf 3227975))) (node (node (lf 25841409253391) (lf 9371846795140289593372) (lf 25841409253391) (lf 25841409253391)) (node (lf 15973728454) (lf 9371954891426951331886) (lf 15973728454) (lf 15973728454)) (node (lf 17114718383) (lf 1130537660177088582) (lf 17114718383) (lf 17114718383)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 963865983540813870) (lf 2483101701) (lf 2483101701)) (node (lf 9076653868811560468630) (lf 9371846796239801221150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 8265042170506912530496) (lf 1826971) (lf 1826971)) (node (lf 134155989614776) (lf 972885277557686284) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 819742003734659206) (lf 1080976071694614604) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228243487) (lf 1008916278968844360) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 8855446079352376918102) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 828752496758816804) (lf 3522845) (lf 3522845))) (node (node (lf 8412490009117514285188) (lf 1144006674798854172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333810761) (lf 8855446056262632734764) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 137998776270870) (lf 7449976939) (lf 7449976939)) (lf 3359063)) (node (node (lf 1581231) (lf 9298167905236374257692) (lf 1581231) (lf 1581231)) (node (lf 48933972254741) (lf 7896071253637961613364) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177961) (lf 1130534363923857512) (lf 16175177961) (lf 16175177961)) (lf 963859940924637212))) (node (node (node (lf 2617434119) (lf 1135006070465912884) (lf 2617434119) (lf 2617434119)) (node (lf 1007677) (lf 9298167906335885885470) (lf 1007677) (lf 1007677)) (node (lf 8389369885) (lf 8855401031261475225664) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 8707538824106122330132) (lf 2089087) (lf 2089087))) (node (node (lf 1261056277933637652) (lf 1008923977362178134) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1581241) (lf 1080981569588297814) (lf 1581241) (lf 1581241)) (node (lf 15638241477) (lf 138001863180296) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 8707746009480191049784) (lf 3391789) (lf 3391789))) (node (node (lf 12416524455) (lf 7895990175650529263644) (lf 12416524455) (lf 12416524455)) (node (lf 5167996939) (lf 819750795330633774) (lf 5167996939) (lf 5167996939)) (node (lf 139104127639757) (lf 1130522264866586662) (lf 139104127639757) (lf 139104127639757)) (lf 3539297)) (node (node (lf 16308953267) (lf 1144006674933071902) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215052822) (lf 1008905279020630068) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936101521842143284) (lf 81369229328392) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 864780749256523806))) (node (node (node (lf 10134659219) (lf 918839882200670272) (lf 10134659219) (lf 10134659219)) (node (lf 1466523) (lf 963865989043896366) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 1144024264971288648) (lf 17114603743) (lf 17114603743)) (node (lf 8389533793) (lf 1062930883168305172) (lf 8389533793) (lf 8389533793))) (node (node (lf 990895282651873428) (lf 1135039055815114819) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026932878649893058) (lf 8264952087519248678956) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986798663) (lf 138003205521420) (lf 7986798663) (lf 7986798663)) (node (lf 3473723) (lf 1044942872669454404) (lf 3473723) (lf 3473723))) (node (node (lf 8633859947400709554314) (lf 8855256896282189807644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827885064449117683724) (lf 8855337970971087274030) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007367613317292) (lf 1130537659237564472) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3252619)) (node (node (lf 103916265447573) (lf 9371729702649489375262) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348821) (lf 8265006136212335362102) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798700558169410289718) (lf 1062940778772611080) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 98967322124340)))) (node (node (node (node (lf 1597573) (lf 864785690951942188) (lf 1597573) (lf 1597573)) (node (lf 101717107957927) (lf 864777995511398430) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007711) (lf 8265105215404137693238) (lf 1007711) (lf 1007711)) (node (lf 16577798361) (lf 1062968266563715080) (lf 16577798361) (lf 16577798361))) (node (node (lf 5838659603) (lf 109956800512067) (lf 5838659603) (lf 5838659603)) (node (lf 12684992669) (lf 1135007172930797622) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 9298239989218691383372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 8560181045397803286550) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 9297870667660967264284) (lf 1368227) (lf 1368227)) (node (lf 48933703852103) (lf 918828887621337132) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621357445551784008) (lf 972858891627593748) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3375437) (lf 9076861052532334362712) (lf 3375437) (lf 3375437))) (node (node (lf 11142328850567594852366) (lf 9298077833243826683932) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192781) (lf 7084369478396991160372) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 129752774836304) (lf 62129856946257) (lf 62129856946257)) (lf 711654507528044572))) (node (node (node (lf 2483200005) (lf 819754099167117364) (lf 2483200005) (lf 2483200005)) (node (lf 4362543159) (lf 8855355976573503766558) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 918839882737614912) (lf 1663131) (lf 1663131)) (node (lf 2089211) (lf 1062968266563715084) (lf 2089211) (lf 2089211))) (node (node (lf 963870386419851398) (lf 1144026463994478659) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114341567) (lf 112161461010508) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 9372026971011221946454) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 1044925280483409956) (lf 3473695) (lf 3473695))) (node (node (lf 10847144907794593103878) (lf 7084324429206577840156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135164195684672269221896) (lf 9372026947921477763116) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 1062934734277804054) (lf 16040943819) (lf 16040943819)) (lf 3539287)) (node (node (lf 1581229) (lf 9372080982320913285148) (lf 1581229) (lf 1581229)) (node (lf 102762089264516544363790356) (lf 9371810779537410097204) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 1130534364192292972) (lf 16443662547) (lf 16443662547)) (lf 1008913529384468508))) (node (node (node (lf 13355901063) (lf 864791188510081078) (lf 13355901063) (lf 13355901063)) (node (lf 417835) (lf 9372080983420424912926) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 9298167925027583557696) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 6789149498030877360148) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 253979) (lf 1135024762163740739) (lf 253979) (lf 253979)) (node (lf 680003) (lf 1135030262674980960) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 138004279394312) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 1044936275599687736) (lf 3457327) (lf 3457327))) (node (node (lf 15637749925) (lf 6715425576528734748700) (lf 15637749925) (lf 15637749925)) (node (lf 1925323) (lf 9297978763947629002798) (lf 1925323) (lf 1925323)) (node (lf 132507057823917) (lf 1130534359494672422) (lf 132507057823917) (lf 132507057823917)) (lf 3211625)) (node (node (lf 31339638579237) (lf 774706002963824670) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 9298122882434240004148) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 1098959680723648520) (lf 16980549861) (lf 16980549861)) (lf 918821190502998046))) (node (node (node (lf 14161207443) (lf 963875879145463872) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 1144009974139043886) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 8855446071655795523656) (lf 2089183) (lf 2089183)) (node (lf 1729451534465237088) (lf 9076861015148939018260) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 12819095703) (lf 1144046259834699888) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878448541828) (lf 7084369473998944649260) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 138004682096652) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 8781623064364780814404) (lf 3408193) (lf 3408193))) (node (node (lf 11068316684945203691532) (lf 7527136358968959959068) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306960629957) (lf 8855355985369596788782) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194347) (lf 1130522266879852612) (lf 16175194347) (lf 16175194347)) (lf 3449251)) (node (node (lf 134702322458773) (lf 810734799982854174) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 900819986669961270) (lf 6510288983) (lf 6510288983)) (node (lf 17114783975) (lf 1044936275599491080) (lf 17114783975) (lf 17114783975)) (lf 107215269986368)))) (node (node (node (node (lf 1597575) (lf 1008900885470511148) (lf 1597575) (lf 1597575)) (node (lf 135802102669463) (lf 9298023791147809767454) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 9298167919530025418806) (lf 1827037) (lf 1827037)) (node (lf 16443580601) (lf 1108015258624950280) (lf 16443580601) (lf 16443580601))) (node (node (lf 5838659591) (lf 1008916280780783688) (lf 5838659591) (lf 5838659591)) (node (lf 1564735) (lf 963875884648546368) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1135024762163740756) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 1062931982679932950) (lf 3408153) (lf 3408153))) (node (node (lf 10773348923200854310916) (lf 819747501627588636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 963864884029325356) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257833) (lf 1130533258775068692) (lf 15638257833) (lf 15638257833)) (lf 3178833)) (node (node (lf 16040452263) (lf 1080949679992766492) (lf 16040452263) (lf 16040452263)) (node (lf 1513271053890756680) (lf 7896026217641687826484) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7584194665) (lf 1130531064315183192) (lf 7584194665) (lf 7584194665)) (lf 810733699330375708))) (node (node (node (lf 13221666949) (lf 918833285130903604) (lf 13221666949) (lf 13221666949)) (node (lf 12953526455) (lf 1080950779504394270) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 9298077853035035983936) (lf 6510321741) (lf 6510321741)) (node (lf 8389566573) (lf 1108015258624950286) (lf 8389566573) (lf 8389566573))) (node (node (lf 3825393673) (lf 123158389325908) (lf 3825393673) (lf 3825393673)) (node (lf 12819226783) (lf 1135019267558703180) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 9372081019704308629600) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 1107975676206120996) (lf 3195173) (lf 3195173))) (node (node (lf 127005875364007) (lf 7895981168451274506268) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906181) (lf 810743596075876398) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930667) (lf 1130538756467507222) (lf 68727060930667) (lf 68727060930667)) (lf 3539291)) (node (node (lf 1974465) (lf 819747501761806366) (lf 1974465) (lf 1974465)) (node (lf 102762974726248130400518164) (lf 8855337974269622157364) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16309182643) (lf 1130538762373087342) (lf 16309182643) (lf 16309182643)) (lf 1134992876326379548))) (node (node (node (lf 1188989884648439812) (lf 1008913531129298998) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1548459) (lf 963864889532268588) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 9372081002112122585152) (lf 6510338135) (lf 6510338135)) (node (lf 1148555359906676926) (lf 9076626827968315326484) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1269899) (lf 1080987068958376032) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 1144052855092527228) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 138005084798984) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506485) (lf 9002983986652628320312) (lf 3506485) (lf 3506485))) (node (node (lf 3154485291) (lf 7896017197248293535772) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921869) (lf 864786791604420654) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127590573) (lf 1130512370469748792) (lf 139104127590573) (lf 139104127590573)) (lf 3342697)) (node (node (lf 31339638464533) (lf 9297933719155262193694) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 9371954894725486215220) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 891795194289242120) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1008893184392585246))) (node (node (node (lf 5704491029) (lf 1008913531800387648) (lf 5704491029) (lf 5704491029)) (node (lf 8389140541) (lf 98967321477172) (lf 8389140541) (lf 8389140541)) (node (lf 6510338137) (lf 9372026963314640552008) (lf 6510338137) (lf 6510338137)) (node (lf 3219847) (lf 6789149499130388987926) (lf 3219847) (lf 3219847))) (node (node (lf 12953313437) (lf 756691609286066204) (lf 12953313437) (lf 12953313437)) (node (lf 12027736542807803314182) (lf 9371765739143089799212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911047) (lf 138003205521422) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 972886377069412422) (lf 3547567) (lf 3547567))) (node (node (lf 90673421238057828838834188) (lf 8855301932278463594524) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129757137707210) (lf 1080959575597416494) (lf 129757137707210) (lf 129757137707210)) (node (lf 140203907735727) (lf 1130534361507938372) (lf 140203907735727) (lf 140203907735727)) (lf 3391869)) (node (node (lf 9002839869819446395028) (lf 9297969747952281223198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385289) (lf 9298059833138968330294) (lf 5973385289) (lf 5973385289)) (node (lf 16577781943) (lf 972885277557686280) (lf 16577781943) (lf 16577781943)) (lf 112163273637964)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135001675037114412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076653869361651925158) (lf 7896107270340352737310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 9372080996614564446262) (lf 1810587) (lf 1810587)) (node (lf 135256306679992) (lf 972859988789870604) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 118208171532435) (lf 112155823800387) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523358271) (lf 1144019869743693888) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 1144037459110920276) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 8781623039076013375510) (lf 3391773) (lf 3391773))) (node (node (lf 125906229469349) (lf 963862689703706652) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120437257) (lf 8265105209906579554348) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145161) (lf 1130494776001740822) (lf 16175145161) (lf 16175145161)) (lf 3424597)) (node (node (lf 1433773) (lf 8855401011470265925660) (lf 1433773) (lf 1433773)) (node (lf 14430134419) (lf 9371765743541136310324) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 1130537661385048152) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 900805692213452828))) (node (node (node (lf 1543577607) (lf 1008905279020490804) (lf 1543577607) (lf 1543577607)) (node (lf 864792845495992488) (lf 8855401012569777553438) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369941) (lf 1080969471202066496) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703804) (lf 7305586274501646270484) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5972860937) (lf 138546787287107) (lf 5972860937) (lf 5972860937)) (node (lf 1581121) (lf 131952670539860) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 137998641561608) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 9076861025044543668262) (lf 3227943) (lf 3227943))) (node (node (lf 8486322021408760414342) (lf 9371720694350722990108) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044953874296258756) (lf 9371756733043346669614) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792233005) (lf 1130504672680280102) (lf 68726792233005) (lf 68726792233005)) (lf 3440993)) (node (node (lf 7717969971) (lf 963862689837924382) (lf 7717969971) (lf 7717969971)) (node (lf 65426780905495) (lf 8855355988668131672116) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 5368807432) (lf 68727329169461) (lf 68727329169461)) (lf 810737553727979550))) (node (node (node (lf 42334217805837) (lf 1135007169977540662) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564843) (lf 819750800967778350) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 9371864833728054919240) (lf 6376054815) (lf 6376054815)) (node (lf 8523849793) (lf 8560172037099036901396) (lf 8523849793) (lf 8523849793))) (node (node (lf 10478164998020038606868) (lf 1144037461594194016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681079912863791333380) (lf 9297942734051098345516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 138001863180300) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 891820483728162884) (lf 3506487) (lf 3506487))) (node (node (lf 11611234443) (lf 7084369465202851627036) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 9298023799943902789678) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 1062950674377408539) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3482023)) (node (node (lf 93089501971846011145191444) (lf 7895990176750040891422) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076770979996205891734) (lf 7379562420672666271798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975031351) (lf 1062931982679457800) (lf 69826975031351) (lf 69826975031351)) (lf 1134993975838007326))) (node (node (node (lf 810733704834072708) (lf 1080971125838446656) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094009373) (lf 1135006073419169844) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 1080976068271833164) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3449251) (lf 828744800177422358) (lf 3449251) (lf 3449251))) (node (node (lf 1581213) (lf 6715326497336932417564) (lf 1581213) (lf 1581213)) (node (lf 127008023060679) (lf 7896071249239915102252) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 1130494775867523092) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 8707836089169320017990) (lf 3293509) (lf 3293509))) (node (node (lf 15906218149) (lf 7896107269240841109532) (lf 15906218149) (lf 15906218149)) (node (lf 130856783528134) (lf 9298122879135705120814) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040943791) (lf 1130531063107223622) (lf 16040943791) (lf 16040943791)) (lf 3539325)) (node (node (lf 31339772796967) (lf 7527091324072197799966) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384969) (lf 8855355989767643299894) (lf 14564384969) (lf 14564384969)) (node (lf 140204310323415) (lf 972886377069330440) (lf 140204310323415) (lf 140204310323415)) (lf 123158389915744))))) (node (node (node (node (node (lf 1138821) (lf 139649252352126) (lf 1138821) (lf 1138821)) (node (lf 65424633159703) (lf 9297978755151535980574) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007709) (lf 1080963973643927606) (lf 1007709) (lf 1007709)) (node (lf 16577896681) (lf 129749620490248) (lf 16577896681) (lf 16577896681))) (node (node (lf 98966516703364) (lf 1144021520621748288) (lf 98966516703364) (lf 98966516703364)) (node (lf 12685058221) (lf 963870387090407478) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 8855446073854818779212) (lf 827427) (lf 827427)) (node (lf 3211529) (lf 8707745990788493377558) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 7895918118056491204636) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 8265042159511796252716) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 81369229385748) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293511) (lf 1062977062656868432) (lf 3293511) (lf 3293511))) (node (node (lf 61026049777679) (lf 918820091528314908) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528134) (lf 9298239972726016966702) (lf 130856783528134) (lf 130856783528134)) (node (lf 9372026984762366017710) (lf 1130538759688732742) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 1008901984982138926) (lf 4630585349) (lf 4630585349)) (node (lf 1515577) (lf 918821191039942686) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 8855337980866691924032) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 118753162035212) (lf 1024123) (lf 1024123))) (node (node (lf 963857191810515078) (lf 1080976073842098252) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341871) (lf 1080973873006903368) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 9298167937122211463254) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 882795692287361060) (lf 3359007) (lf 3359007))) (node (node (lf 8412526037914533249156) (lf 6420241642551826022428) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852041) (lf 9298167914032467279916) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 972859991139221526) (lf 16040960235) (lf 16040960235)) (lf 3408215)) (node (node (lf 1974447) (lf 9371954881531346681884) (lf 1974447) (lf 1974447)) (node (lf 64327403610133) (lf 8265006135112823734324) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507124990184) (lf 1130537662458789992) (lf 132507124990184) (lf 132507124990184)) (lf 963856087936163868))) (node (node (node (lf 4764917767) (lf 1144013272338382900) (lf 4764917767) (lf 4764917767)) (node (lf 516147) (lf 9371954882630858309662) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 9298122889031309770816) (lf 15101305037) (lf 15101305037)) (node (lf 8523800687) (lf 9002686729286012026900) (lf 8523800687) (lf 8523800687))) (node (node (lf 1261056277933637640) (lf 1080981569252753494) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 565315) (lf 1135024765116842070) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 138001997414408) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 9002893914660080746552) (lf 3457325) (lf 3457325))) (node (node (lf 15637749927) (lf 8855220867485170778140) (lf 15637749927) (lf 15637749927)) (node (lf 1679563) (lf 7896026214343152943150) (lf 1679563) (lf 1679563)) (node (lf 139104127639725) (lf 1130531060959739942) (lf 139104127639725) (lf 139104127639725)) (lf 3162467)) (node (node (lf 16308920467) (lf 6420241643651337650206) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038389123694614) (lf 1080962874132299828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549875) (lf 972858889278226440) (lf 16980549875) (lf 16980549875)) (lf 864777994370547742))) (node (node (node (lf 12013707411) (lf 105564055699520) (lf 12013707411) (lf 12013707411)) (node (lf 2056371) (lf 1008901985317683246) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 8855401035659521736776) (lf 1827031) (lf 1827031)) (node (lf 8389533761) (lf 8560262109091584475156) (lf 8389533761) (lf 8389533761))) (node (node (lf 1302559) (lf 1135039060579942512) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 8855247897879028072492) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986798631) (lf 138004279394316) (lf 7986798631) (lf 7986798631)) (node (lf 3506491) (lf 1062957271447371844) (lf 3506491) (lf 3506491))) (node (node (lf 1417261) (lf 9297978754052024352796) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 9371846805035894243374) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1130538758749208632) (lf 1957999) (lf 1957999)) (lf 3277175)) (node (node (lf 134702591025317) (lf 6715425577628246376478) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 8855301946572114755638) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783987) (lf 882806686598234120) (lf 17114783987) (lf 17114783987)) (lf 100066833752118)))) (node (node (node (node (lf 1138823) (lf 918828892922937388) (lf 1138823) (lf 1138823)) (node (lf 101717107957911) (lf 7896071241543333707806) (lf 101717107957911) (lf 101717107957911)) (node (lf 680011) (lf 8855401025763917086774) (lf 680011) (lf 680011)) (node (lf 16577798329) (lf 1098997064119549960) (lf 16577798329) (lf 16577798329))) (node (node (lf 3691241495) (lf 963880282359513160) (lf 3691241495) (lf 3691241495)) (node (lf 16980091053) (lf 900825489865244736) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 9372026965513663807564) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 8707754997987748134934) (lf 3195149) (lf 3195149))) (node (node (lf 1400995) (lf 9371657643955939688476) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 8265060173910305767468) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145191) (lf 1130522263658627092) (lf 16175145191) (lf 16175145191)) (node (lf 3391821) (lf 9076861061328427384936) (lf 3391821) (lf 3391821))) (node (node (lf 11745452199) (lf 9371864809538799108124) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 7379517383576880857140) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211049) (lf 138004547862608) (lf 7584211049) (lf 7584211049)) (lf 92369916755996))) (node (node (node (lf 4630683653) (lf 864790095440904244) (lf 4630683653) (lf 4630683653)) (node (lf 4362543157) (lf 9298077834343338311710) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 7896125303430559924288) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056435) (lf 1108015258624950284) (lf 2056435) (lf 2056435))) (node (node (lf 1543675913) (lf 117658683621460) (lf 1543675913) (lf 1543675913)) (node (lf 12819292335) (lf 963882481718313036) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 9372081014206750490710) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 1062939679261327396) (lf 3490079) (lf 3490079))) (node (node (lf 10847144912192639614982) (lf 7379472334386467536924) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502125765) (lf 9372080991117006307372) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943787) (lf 1130533258909286422) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 1974445) (lf 774711505488019486) (lf 1974445) (lf 1974445)) (node (lf 102762974726248130400632852) (lf 7527172400960118521908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 1130537662727225452) (lf 16443662515) (lf 16443662515)) (lf 1080953531236483100))) (node (node (node (lf 13356032135) (lf 918834384642531382) (lf 13356032135) (lf 13356032135)) (node (lf 94905178124558540946620442) (lf 864785697729937452) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832738461) (lf 9371954901322555981888) (lf 14832738461) (lf 14832738461)) (node (lf 1148555360443678942) (lf 7969741118750436147220) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1286299) (lf 1144031961552699459) (lf 1286299) (lf 1286299)) (node (lf 1614019) (lf 1144037461929738336) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 129752774836232) (lf 16443547845) (lf 16443547845)) (node (lf 3375413) (lf 1062950674377605176) (lf 3375413) (lf 3375413))) (node (node (lf 15637881001) (lf 7084360458003596869660) (lf 15637881001) (lf 15637881001)) (node (lf 1663115) (lf 9371765740242601426990) (lf 1663115) (lf 1663115)) (node (lf 139104396091597) (lf 1130537658029604902) (lf 139104396091597) (lf 139104396091597)) (lf 3228009)) (node (node (lf 31339638579221) (lf 7895981169550786134046) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415255) (lf 9371909858729212428340) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 738672804676943880) (lf 16980549813) (lf 16980549813)) (lf 89620801552414))) (node (node (node (lf 1220629) (lf 1008911876090232867) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 864790095776448564) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 9298167929425630068808) (lf 1826975) (lf 1826975)) (node (lf 3162371) (lf 6789140491931134230550) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 1144052854756982908) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 7896026213243641315372) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 138005084798988) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 9076770969544670511172) (lf 3440961) (lf 3440961))) (node (node (lf 11068532865973856059428) (lf 864776895999770652) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1062970472097464516) (lf 9371864819434403758126) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735783) (lf 1130531062973005892) (lf 140203907735783) (lf 140203907735783)) (lf 3187075)) (node (node (lf 6936804533563976614036) (lf 7896017198347805163550) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 7896107283534492270646) (lf 5973401673) (lf 5973401673)) (node (lf 17114783959) (lf 1062950674377408520) (lf 17114783959) (lf 17114783959)) (lf 109964250382408)))) (node (node (node (node (lf 1204363) (lf 1008900880973979692) (lf 1204363) (lf 1204363)) (node (lf 135801968418967) (lf 9371810767442782191646) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 9371954895824997842998) (lf 1810643) (lf 1810643)) (node (lf 16443449529) (lf 675621309442588684) (lf 16443449529) (lf 16443449529))) (node (node (lf 5838921751) (lf 1080973869248479299) (lf 5838921751) (lf 5838921751)) (node (lf 4362592311) (lf 1008911880922333248) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 1144031961552699476) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 1071939182068891670) (lf 3424537) (lf 3424537))) (node (node (lf 10773348927598900822020) (lf 864783497901375516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259986953) (lf 1008900880974118956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145189) (lf 1130534358286712852) (lf 16175145189) (lf 16175145189)) (lf 3244369)) (node (node (lf 16040583343) (lf 1134992876326518812) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 8264961099116549947444) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 1062968269717995608) (lf 62129722695761) (lf 62129722695761)) (lf 819740898585133084))) (node (node (node (lf 13221798021) (lf 98966985932852) (lf 13221798021) (lf 13221798021)) (node (lf 12416639145) (lf 1134993975838146590) (lf 12416639145) (lf 12416639145)) (node (lf 8389402717) (lf 9371864829330008408128) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 6051207677487115059220) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5972877321) (lf 131952334995540) (lf 5972877321) (lf 5972877321)) (node (lf 17114325167) (lf 1144026466813460556) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 9372081028500401651824) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 9076861023945032040484) (lf 3260709) (lf 3260709))) (node (node (lf 6715398561535624495238) (lf 8264916049926136627228) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044953874296258756) (lf 8264952088618760306734) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930637) (lf 90170356006948) (lf 68727060930637) (lf 68727060930637)) (lf 3318163)) (node (node (lf 1080969475363537064) (lf 864783498035593246) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1761367) (lf 9371846808334429126708) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 1130538762775740532) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1144003926019784732))) (node (node (node (lf 1006739467) (lf 1080963977066709046) (lf 1006739467) (lf 1006739467)) (node (lf 1548443) (lf 1008900885806055468) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 918844280784126024) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 7305793440084505690132) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286173) (lf 1135030262339436640) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 6715398563727063498796) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 138005219033096) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 9076770962947600744504) (lf 3359031) (lf 3359031))) (node (node (lf 3154468875) (lf 8264952078723155656732) (lf 3154468875) (lf 3154468875)) (node (lf 42336231399437) (lf 7896071250339426730030) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 138001057972280) (lf 130307497500845) (lf 130307497500845)) (lf 3244397)) (node (node (lf 64325255864357) (lf 9371720695450234617886) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 9298239976024551850036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 82468740972552) (lf 2023543) (lf 2023543)) (lf 1080953531370700830))) (node (node (node (lf 5704425477) (lf 1080969471201902627) (lf 5704425477) (lf 5704425477)) (node (lf 4094074925) (lf 963869287578779700) (lf 4094074925) (lf 4094074925)) (node (lf 6510338129) (lf 9372081006510169096264) (lf 6510338129) (lf 6510338129)) (node (lf 3293443) (lf 7305658333195195957270) (lf 3293443) (lf 3293443))) (node (node (lf 15100797085) (lf 6346391615862070296604) (lf 15100797085) (lf 15100797085)) (node (lf 98531217821732469624815622) (lf 7379562415175108132908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 138004279394318) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 1044943972181082182) (lf 3178821) (lf 3178821))) (node (node (lf 11068532865973856010252) (lf 9298023790048298139676) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062970472097464516) (lf 1144009971320127534) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194287) (lf 1130538759554515012) (lf 16175194287) (lf 16175194287)) (lf 3416479)) (node (node (lf 9002857884217955877012) (lf 9371756724247253647390) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 9371846809433940754486) (lf 6510288969) (lf 6510288969)) (node (lf 16577650871) (lf 1044942872669356040) (lf 16577650871) (lf 16577650871)) (lf 13087604820)))) (node (node (node (node (lf 1089541) (lf 1144008871808360492) (lf 1089541) (lf 1089541)) (node (lf 9076653869361651925142) (lf 8265042151815214858270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 7527172407557188288576) (lf 1827027) (lf 1827027)) (node (lf 135256306548920) (lf 1062931982679457804) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 100615985488007) (lf 963882476215304259) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309039) (lf 918844286421270600) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 1135039055815114836) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 8707908120375079010326) (lf 3440925) (lf 3440925))) (node (node (lf 125905424130181) (lf 1008898685977493532) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333745221) (lf 8855401020266358947884) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145129) (lf 1130504671606538262) (lf 16175145129) (lf 16175145129)) (lf 3473749)) (node (node (lf 16174669997) (lf 9298122869240100470812) (lf 16174669997) (lf 16174669997)) (node (lf 16309182611) (lf 7379562419573154644020) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 1130538760896692312) (lf 132507192107241) (lf 132507192107241)) (lf 918820090991370268))) (node (node (node (lf 2617319431) (lf 1008913530995081268) (lf 2617319431) (lf 2617319431)) (node (lf 516157) (lf 9298122870339612098590) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 1135012667535818816) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 675621313334919188) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5973155861) (lf 139648916504660) (lf 5973155861) (lf 5973155861)) (node (lf 1441187619047702584) (lf 138549740404820) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 137998775795720) (lf 6778560549) (lf 6778560549)) (node (lf 3260711) (lf 7305793459875714990136) (lf 3260711) (lf 3260711))) (node (node (lf 8486322024707295297670) (lf 6715398554930970476572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127557845983430) (lf 7084369475098456277038) (lf 127557845983430) (lf 127557845983430)) (node (lf 110016382146554406048989228) (lf 1130511269750145062) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473761)) (node (node (lf 12282405043) (lf 1008898686111711262) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 9298077846437966217268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936101522781798484) (lf 118753161478152) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 810734798842003486))) (node (node (node (lf 9887797112474035109892) (lf 900825489529700416) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1564827) (lf 864786797241565230) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 963880277192114248) (lf 8523603999) (lf 8523603999)) (node (lf 8523751521) (lf 891794095449096212) (lf 8523751521) (lf 8523751521))) (node (node (lf 10478164998020038606860) (lf 1144037459110920259) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681115941660810297348) (lf 9371729710346070769708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 138001997414412) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 7969885260326791331908) (lf 3522871) (lf 3522871))) (node (node (lf 15772000427) (lf 7527091322972686172188) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 9371810776238875213870) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 1062950677531951160) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195253)) (node (node (lf 93091568025198314593337364) (lf 8264925058224903012382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 7527136373262611120182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 65427854778423) (lf 90165322481672) (lf 65427854778423) (lf 65427854778423)) (lf 1144001175226966046))) (node (node (node (lf 85771907383428) (lf 1135012670153392192) (lf 85771907383428) (lf 85771907383428)) (node (lf 8389107757) (lf 1144013272673927220) (lf 8389107757) (lf 8389107757)) (node (lf 15101305049) (lf 1144026463994544204) (lf 15101305049) (lf 15101305049)) (node (lf 3482023) (lf 7969822184643240591382) (lf 3482023) (lf 3482023))) (node (node (lf 1843357) (lf 7084261378811794538524) (lf 1843357) (lf 1843357)) (node (lf 15503909063) (lf 8265006130714777223212) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 828747553519894548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 9076861042636729712710) (lf 3342661) (lf 3342661))) (node (node (lf 15906349229) (lf 8265042150715703230492) (lf 15906349229) (lf 15906349229)) (node (lf 14899822790) (lf 9371909855430677545006) (lf 14899822790) (lf 14899822790)) (node (lf 17114718439) (lf 1062958374113345606) (lf 17114718439) (lf 17114718439)) (lf 3359103)) (node (node (lf 65424767508531) (lf 819741999237611550) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101272265) (lf 9298077847537477845046) (lf 15101272265) (lf 15101272265)) (node (lf 140204310323383) (lf 1044943972181000200) (lf 140204310323383) (lf 140204310323383)) (lf 131952670957680))))) (node (node (node (node (node (lf 1204357) (lf 139651064332414) (lf 1204357) (lf 1204357)) (node (lf 93694038668630720082395158) (lf 7379562407478526738462) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778323) (lf 1135007169977679926) (lf 778323) (lf 778323)) (node (lf 16577896665) (lf 134148203872264) (lf 16577896665) (lf 16577896665))) (node (node (lf 1237015) (lf 918844280247222339) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 1008906383364194358) (lf 12685058205) (lf 12685058205)) (node (lf 942183) (lf 9298167931624653324364) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 891795194960723990) (lf 3227913) (lf 3227913))) (node (node (lf 319523) (lf 8264852999531353325596) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 8855337969871575646252) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353597059760200) (lf 137998642053140) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3342663) (lf 1108015258624950352) (lf 3342663) (lf 3342663))) (node (node (lf 11142112669538808283150) (lf 8265060165114212745244) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750395977) (lf 9372026949020989390894) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 138003205521488) (lf 1974385) (lf 1974385)) (lf 3178881))) (node (node (node (lf 2483134469) (lf 1008901980485607470) (lf 2483134469) (lf 2483134469)) (node (lf 35737953558581) (lf 7896125284738862252062) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 9298059838636526469184) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 129749620490252) (lf 1040507) (lf 1040507))) (node (node (lf 963870386419851410) (lf 1135019267223158860) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341855) (lf 1135017068535447624) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 9371954913417183887446) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 891802891542118436) (lf 3408159) (lf 3408159))) (node (node (lf 8412526040113556504708) (lf 6641602571436743295004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 9371954890327439704108) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 1130522263792844822) (lf 15906726091) (lf 15906726091)) (lf 3424599)) (node (node (lf 1417385) (lf 9298239962830412316700) (lf 1417385) (lf 1417385)) (node (lf 64327135043605) (lf 8855301945472603127860) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 1130538761970434152) (lf 7986913395) (lf 7986913395)) (lf 1008895937198424092))) (node (node (node (lf 4765048839) (lf 1144013269854871604) (lf 4765048839) (lf 4765048839)) (node (lf 516139) (lf 9298239963929923944478) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 9371909865326282195008) (lf 16980386013) (lf 16980386013)) (node (lf 8523800671) (lf 738671708118220820) (lf 8523800671) (lf 8523800671))) (node (node (lf 1261056277933621256) (lf 1080981565829988419) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 581699) (lf 1144031964371599446) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 16844980232) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 8560181064089500958776) (lf 3359023) (lf 3359023))) (node (node (lf 128105521160359) (lf 9297942725255005323292) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772262603) (lf 8264961095818015064110) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1062940781927301158) (lf 130307900154029) (lf 130307900154029)) (lf 3309923)) (node (node (lf 8929043885775664726162) (lf 6715389548831227346974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 1144013269855010868) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662517) (lf 1044916484389896200) (lf 16443662517) (lf 16443662517)) (lf 900809546275553310))) (node (node (node (lf 14161191059) (lf 105558753960000) (lf 14161191059) (lf 14161191059)) (node (lf 2056347) (lf 1080959579355742254) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 9298122893429356281928) (lf 17114587351) (lf 17114587351)) (node (lf 8389402689) (lf 8707836061681529323540) (lf 8389402689) (lf 8389402689))) (node (node (lf 10551816850382935736334) (lf 1144046257687216240) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412634141899923931268) (lf 9297969755648862617644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 129752774836236) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 8560262135479863541828) (lf 3350935) (lf 3350935))) (node (node (lf 24741897609229) (lf 9371765730346996776988) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 918829987132964910) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574767) (lf 1130512371275055172) (lf 69826572574767) (lf 69826572574767)) (lf 3309943)) (node (node (lf 134702591025301) (lf 7084360459103108497438) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 9298023804341949300790) (lf 5973401685) (lf 5973401685)) (node (lf 16577880279) (lf 891813885987192840) (lf 16577880279) (lf 16577880279)) (lf 105564391891008)))) (node (node (node (node (lf 1204359) (lf 94563637682220) (lf 1204359) (lf 1204359)) (node (lf 101717107859607) (lf 8265006123018195828766) (lf 101717107859607) (lf 101717107859607)) (node (lf 679963) (lf 9298122883533751631926) (lf 679963) (lf 679963)) (node (lf 16577667257) (lf 1062977062656868360) (lf 16577667257) (lf 16577667257))) (node (node (lf 5838725143) (lf 963880284506996808) (lf 5838725143) (lf 5838725143)) (node (lf 16980091037) (lf 918839888374759488) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 9372081008709192351820) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 972859988790345750) (lf 3244303) (lf 3244303))) (node (node (lf 1466531) (lf 774711505353801756) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 8855355984270085161004) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 1130531059751780372) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440973) (lf 9076870070726705397868) (lf 3440973) (lf 3440973))) (node (node (lf 16040452267) (lf 963856087936303132) (lf 16040452267) (lf 16040452267)) (node (lf 1513262256791060552) (lf 7527091336166825705524) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129856913489) (lf 138004682096720) (lf 62129856913489) (lf 62129856913489)) (lf 774704902311346204))) (node (node (node (lf 4630814725) (lf 864790088998453300) (lf 4630814725) (lf 4630814725)) (node (lf 106115288719541) (lf 9371864810638310735902) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 8265060184905422045248) (lf 1810525) (lf 1810525)) (node (lf 2056427) (lf 972859988789870606) (lf 2056427) (lf 2056427))) (node (node (lf 3825393685) (lf 117653516222531) (lf 3825393685) (lf 3825393685)) (node (lf 12819292319) (lf 1008918477992099916) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 9298240000213807661152) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 1071946878650286116) (lf 3522847) (lf 3522847))) (node (node (lf 100617059377319) (lf 7527046286976412385308) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147973) (lf 7084360467899201519662) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 1130534358420930582) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835)) (node (node (lf 1581225) (lf 783718704742776862) (lf 1581225) (lf 1581225)) (node (lf 102762974708232082422267924) (lf 900818887158333492) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880275) (lf 1108015261108060268) (lf 16577880275) (lf 16577880275)) (lf 1080949679992627228))) (node (node (node (lf 4899020807) (lf 100061195821110) (lf 4899020807) (lf 4899020807)) (node (lf 1564861) (lf 900814494748966956) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 9298239982621621616704) (lf 16980353181) (lf 16980353181)) (node (lf 1148555360443678910) (lf 828743700665794580) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1302683) (lf 1080987066810892384) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 1135039058768003184) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 138004547862536) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 1098979471933440056) (lf 3391797) (lf 3391797))) (node (node (lf 1044936279962468516) (lf 7379508363183486566428) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 7379562416274619760686) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 1130538757541249062) (lf 139104396091565) (lf 139104396091565)) (lf 3260777)) (node (node (lf 64325255864371) (lf 8264916051025648255006) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 8855446060660679245876) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 747680004065902600) (lf 16443547829) (lf 16443547829)) (lf 86867056287774))) (node (node (node (lf 5704425491) (lf 1008911880586788928) (lf 5704425491) (lf 5704425491)) (node (lf 4362575917) (lf 900818892795478068) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 9371954905720602493000) (lf 17114587295) (lf 17114587295)) (node (lf 3187075) (lf 738672807629848598) (lf 3187075) (lf 3187075))) (node (node (lf 999903581552459926) (lf 1144052852273938499) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687899719) (lf 8264961094718503436332) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257831) (lf 138001057775630) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 9003074065242245660740) (lf 3506497) (lf 3506497))) (node (node (lf 11068532857727317475340) (lf 7896071240443822080028) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 120960038027460) (lf 963865983540953134) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194343) (lf 1062957274601717828) (lf 16175194343) (lf 16175194343)) (lf 3219847)) (node (node (lf 9002857885867424759972) (lf 8264952079822667284510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332425) (lf 8265042165009354391606) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783927) (lf 891820483057057800) (lf 17114783927) (lf 17114783927)) (lf 112161460944931)))) (node (node (node (node (lf 1335443) (lf 1008913530458210348) (lf 1335443) (lf 1335443)) (node (lf 135801968320663) (lf 7527172388865490616350) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 9298239977124063477814) (lf 1810635) (lf 1810635)) (node (lf 15638143161) (lf 81369229328396) (lf 15638143161) (lf 15638143161))) (node (node (lf 47832447049751) (lf 1135017065582231619) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 1080969474960392256) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 1080987063388209236) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 8560262110191096102934) (lf 3490073) (lf 3490073))) (node (node (lf 99517413531813) (lf 918826693429919772) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852101) (lf 1080958476085788716) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241481) (lf 1130537656821645332) (lf 15638241481) (lf 15638241481)) (lf 3375445)) (node (node (lf 11745468585) (lf 1144000075715477532) (lf 11745468585) (lf 11745468585)) (node (lf 5839167571) (lf 8855256909476329340980) (lf 5839167571) (lf 5839167571)) (node (lf 7584194641) (lf 1130533263338471512) (lf 7584194641) (lf 7584194641)) (lf 864780749122306076))) (node (node (node (lf 1105927) (lf 98961684193332) (lf 1105927) (lf 1105927)) (node (lf 12953526453) (lf 1144001175227105310) (lf 12953526453) (lf 12953526453)) (node (lf 6510321693) (lf 963875879145603136) (lf 6510321693) (lf 6510321693)) (node (lf 139104664527069) (lf 6789077440436839301140) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5973155863) (lf 131948912214083) (lf 5973155863) (lf 5973155863)) (node (lf 17114325151) (lf 117659019165780) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 16844423176) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 7969822193439333613606) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707362447522) (lf 8855211860285916020764) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118760746303684) (lf 8855247898978539700270) (lf 118760746303684) (lf 118760746303684)) (node (lf 68727060930605) (lf 137999715794980) (lf 68727060930605) (lf 68727060930605)) (lf 3375457)) (node (node (lf 1466419) (lf 900812295054622750) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 918833285667848244) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 81365202731016) (lf 2007157) (lf 2007157)) (lf 1144000075715338268))) (node (node (node (lf 111062084173963) (lf 1080963973643788342) (lf 111062084173963) (lf 111062084173963)) (node (lf 2056381) (lf 1080958479844114476) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 7896125307828606435400) (lf 6510338079) (lf 6510338079)) (node (lf 8523849841) (lf 882786896194338836) (lf 8523849841) (lf 8523849841))) (node (node (lf 10478020865789331144716) (lf 1135030259721961539) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412161093) (lf 7084333445201925619756) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 137998641561612) (lf 7449944167) (lf 7449944167)) (node (lf 3408183) (lf 8707908139066776682552) (lf 3408183) (lf 3408183))) (node (node (lf 7181033515) (lf 8855247889082935050268) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162629) (lf 8265006131814288850990) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 1130522266074546232) (lf 139104127393965) (lf 139104127393965)) (lf 3285391)) (node (node (lf 64325255864341) (lf 7084333437505344225310) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 9372026952319524274228) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975260727) (lf 972859988789870600) (lf 69826975260727) (lf 69826975260727)) (lf 1080950779504255006))) (node (node (node (lf 5704687637) (lf 1080969474624847936) (lf 5704687637) (lf 5704687637)) (node (lf 4094074909) (lf 1008905283852566580) (lf 4094074909) (lf 4094074909)) (node (lf 6510321753) (lf 963882476215369804) (lf 6510321753) (lf 6510321753)) (node (lf 3318163) (lf 747680006884605974) (lf 3318163) (lf 3318163))) (node (node (lf 1581215) (lf 6420178592157042720796) (lf 1581215) (lf 1581215)) (node (lf 14430052551) (lf 7527136367765052981292) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 129752774836238) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 1062958370958999622) (lf 3195205) (lf 3195205))) (node (node (lf 15906218155) (lf 9371810766343270563868) (lf 15906218155) (lf 15906218155)) (node (lf 129757137707204) (lf 8265105211006091182126) (lf 129757137707204) (lf 129757137707204)) (node (lf 17114718443) (lf 138001997496390) (lf 17114718443) (lf 17114718443)) (lf 3441021)) (node (node (lf 9002857885867424645268) (lf 7084369466302363254814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 7896125297933001785398) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421719) (lf 1062957271447273480) (lf 140204310421719) (lf 140204310421719)) (lf 117660831776854)))) (node (node (node (node (lf 872488965) (lf 864786796906020910) (lf 872488965) (lf 872488965)) (node (lf 9076626847213796245654) (lf 8855337962174994251806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 900825484228100160) (lf 1827019) (lf 1827019)) (node (lf 1108019664322756792) (lf 90165322481676) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 118208171532423) (lf 1008918477656555596) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309023) (lf 109962437754952) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 1144046255204073556) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 9076861016248450646038) (lf 3473693) (lf 3473693))) (node (node (lf 125906229502117) (lf 1080956280015552540) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 9298122878036193493036) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638012073) (lf 1130511268676403222) (lf 15638012073) (lf 15638012073)) (lf 3490133)) (node (node (lf 1433769) (lf 9371909845535072895004) (lf 1433769) (lf 1433769)) (node (lf 1089988771729391762) (lf 7527136372163099492404) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194349) (lf 1062977065811017832) (lf 16175194349) (lf 16175194349)) (lf 89620667334684))) (node (node (node (lf 4764803079) (lf 1080962877555081268) (lf 4764803079) (lf 4764803079)) (node (lf 499763) (lf 9371909846634584522782) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 1144019866924777536) (lf 8389369933) (lf 8389369933)) (node (lf 1139548160517701820) (lf 7969669061156398088212) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5973155849) (lf 139646433132611) (lf 5973155849) (lf 5973155849)) (node (lf 1581247) (lf 139649252048980) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 137999849668616) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 882806687403638840) (lf 3309863) (lf 3309863))) (node (node (lf 11342766245) (lf 7084333436405832597532) (lf 11342766245) (lf 11342766245)) (node (lf 127557845983428) (lf 7379517380278345973806) (lf 127557845983428) (lf 127557845983428)) (node (lf 139104396091627) (lf 1130512369261789222) (lf 139104396091627) (lf 139104396091627)) (lf 3490145)) (node (node (lf 12148170899) (lf 1080956280149770270) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 9371864822732938641460) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936101522781667380) (lf 882786895388639240) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 819744752982736926))) (node (node (node (lf 1215997189164187654) (lf 900825483422752832) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 2056383) (lf 900815594260594734) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 1080973869248577608) (lf 15101321431) (lf 15101321431)) (node (lf 8523751489) (lf 972858889278717972) (lf 8523751489) (lf 8523751489))) (node (node (lf 85837127663780156267462668) (lf 1144037463741677664) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907840344261) (lf 7084360466799689891884) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 16844980236) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035))) (node (node (lf 11745452171) (lf 7896026204447548293148) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 900815588623450158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368015970476) (lf 1130533261190987832) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3277173)) (node (node (lf 101716973740181) (lf 8855220868584682405918) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 864791189650931766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798732086116386390102) (lf 1062939679260966920) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 94569275613228))) (node (node (node (lf 98966516703378) (lf 1135012667535679552) (lf 98966516703378) (lf 98966516703378)) (node (lf 8389107741) (lf 864791195288076342) (lf 8389107741) (lf 8389107741)) (node (lf 123709958095064) (lf 8855401037858544992332) (lf 123709958095064) (lf 123709958095064)) (node (lf 3514795) (lf 8707691947592964833302) (lf 3514795) (lf 3514795))) (node (node (lf 15101075613) (lf 7379409283991684235292) (lf 15101075613) (lf 15101075613)) (node (lf 8486466154191170060422) (lf 8855301941074556616748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1130504671472320532) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 1044953867785797712) (lf 3162439) (lf 3162439))) (node (node (lf 1062952877763674276) (lf 8855337961075482624028) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15973564614) (lf 8855446057362144362542) (lf 15973564614) (lf 15973564614)) (node (lf 140203773452463) (lf 1130533262130511942) (lf 140203773452463) (lf 140203773452463)) (lf 3383707)) (node (node (lf 31339772698647) (lf 7896026205547059920926) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687688) (lf 9371864823832450269238) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310192311) (lf 1062958370958917640) (lf 140204310192311) (lf 140204310192311)) (lf 131954482937968))))))
set_option maxRecDepth 524288 in
private def p28543 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b02242cff91d450f1e26f82f281d73aac07584850906120425a8ead0df63acc1e38ea1007a16f475186170c261bfc75882cf09da403c25c868b0d123a943738735065e1da435f82ff02560ed40c085df0c8619142d145bd807a080409686b70eda1a0c2de8052878f0f1c3808ea2878f13bc25a8ead1fe23a9c80382cf1a6e34d4198861105fe3ac423283c709723a947b28f571fff0da42164fe58bca12a225ac4b51d6218443098fe49fe700fc7f04ff1a00e12047ff4fe9865e1482380c6171fe63aa237dc60b0c1a3f9233bc0ad1cdd04ee085813a89c719dc37d43a58e023e62076c0b51d5103ae7558d37074a138c2768ff11d524024751860d1d663fa47508107007a139480786890e6a1afc096812b016a02ec0fc81811cde391c7a380eb01da194471881850b473abc2d18fb09fd313b47f44ff5820e00f47cec4e51f391d76292855c8b7b3fd48034333859a0cca1d2ceab1d5a138c1678ff11d52402c750803d20123a8c80786850ede1d7430686131d663ac42d386330b7a0e841d28ea5201a391a807c2cf00a600740128ea5065e130c174500d865e130c7c1500b9fe23aa427690091fd23a8a804cff1200f02fc75450058d361a9a801c16104d13e367c686f6a00300941ee4ff19fe2185c7514ff189da0b3c19882ff07963fe2271ceab1d4e3fc42718eaa9ff302cc737433380660cca7fbc10709ce04b20a3c4ef028d138e7fa8ff71d66138c7c44ff79fda3a847fc8e6f1fee08440598ea29fff3fd47c44ffd8eea3fee39c847a9fef13bc0858ff69ff313bc08582171fef051409d4fed807e3fd47f680529feb00740128ea5059a130c199c33305d13fce2778fe89fe33f9430686ff9d4e3aa401f8eb31fc21bfc3b686831c3f387c0294fef8e0a3f5c0954fed8d163fae37387071f313fa60a38fe7816a39ba7f2cea91fc702fc7514fe1858e138c1db82f49fbf064c7b04fdd832604e27edcfcf0a013f66001800f00f93f5e39a86be9fab127c2c24fd3895a141a7e8c5071f9f0bcc7e6cf810e910f7616284b907420b72178c2c705e10f6e1ed841d07b93f2e1d182dc8e8b0b343a24fc98d12014a7e3c2051f753f16180832d0a0e12c47524e1f8046007c70f43bb89c60eec17a42218e6a1a2210fc21f04b20882015c10500553eee0838fba9f87041c100812d1f16142235dc6bb0d1f1d8c3474fc187960bfa7dfc0070006028a7dec00301493eee26e8043025907de2f685ef014d07ce0fb825103e53ee623282f707a93cce0268f329f6f11ac2b8864c9e830ad47a04ae784e609b41378ae69ec73d8c333866115a53d8e565865b159902ae20c841305621942053c0ab001e029a2b1c5ef1ec5157e1a2837c891f158c247855e8ca7095c12786528d8b1d6c3624fb589b6141a7d9c4d1024d3ec629285849f5f0ab410c4fad80c602927d5c48d091e16127d4c6e70ea53e9e26487789f4b018c040413d89f204f27d1c2cd088a0baa7d0c2090f061b663b586d89f3f04340ad801a9f1300fc7c44f9d840204b27cdc01109513e6627382f3858e0bca3afc2c7008e0bd235ac6b50eae1d7a7cbc03300f93e5608584f509513e4e37886829f2309542164f8f88c20df27c6c76f0d093e2e37887488e273e043894f89858e0bcc02986ff0eda1a0a7c3c7770e371dac38d4f85895218b42d7842c9f0700cc17442db858a0b6a7c0c76d0dfd044e08281128b5718b42d54f7f858a12c418c82da8b5716ac216402b83a612cc01581149efb12c418e85069ef7018c03e4f7988de0adc3294f778c56119c2ff86509eeb032c14f808d01d10d9e155862b0bca19421b1c36308060d9a7b9c62b0556194a7b8c3c11edf19ec3544f6d9eda3134624865718953db67b68cb10cb632ba7b6c65f0cca32ca31fc44b0c7d3dae1a5862f08d615dc329825b0a5d0216314863d0c7e16a426384a880ff01fc00380848ce700cc1724671800219cc3384f698c561794328841d0b691a563b586949ecf0ad432a4f6589860b8a0a3c10b041e051c09d4f638562193a7b0c10b09de051409c4f5f8bc6120c2834f5d837a086a7adc03301013d6603180a88cab18ac32a4f5789920dac171476189920dac17546778cee1d82359c4d1006a0b9a0c8c76f0d65034e0f5808080af034c02b418d832206341344f55888a3d0e1a2836e8d4b3d0c3524f53899615727a8c62b0ca53d3e315813d09ea13e432a4f4d89f204ea7a5c10b02793d2603480a29e8f018c0514f458cc62d6a7a1c77f0e6d3d06315846b0b06194a79fc10b09f604f279ec44506dd3cee298816c8eab1d8c3aa4f3985123cde314863e9e6b1dbc37b4f3389f604ea798c7370e471dfc39147298d361ce2361c7750d851c9e3a087288cf719ec3934f2f8a3e0cfa796c6d10ed61a72327c62b0c9d3cae37b876f0e951de6292855a8eb319fc3bc467d8cfa1d62794c10d021e09a278cc2951e313c9e375869b8eea1a6a792c1dd0dd61b3e3ba86ce9e470b44169842c9e430e5c1e04159837a056278fc27304e226020acc159050a09a278ec0c90886036a78dc39f08592cfe14b8295167d3c660dc82088e8b133417446f18eda1ada340c6810de119be337874509151b2e3ad86ca8d8f1dfc36347738eea1dca78bc6e91e2b1dfc35246ad8e821ab23bec77f0ef919fe33f86a09e27032c22b829901d1) (q (ReplayFast.packedGroup 6 0x58a326c62b0c9918f631586508273042c09c4137821604da071c0cd01c5049e0848126824b0424092412182120482091c109024504d6085813485cb0b3417242eb859a0baa297c62f0a5d18ee314863c8c7318a431d439f8c5218e217fc2cf05fd071e08781c685a70b4c1cf40ef819e03ba320c6290c810b9e16682e685c70b3417140ed809203b23b3c46b0ecd223e27b8fd6828f01240a3476985623dda3b0c62b1ef11d4e0268f3e8d670b34359421184c2096c10d41e3863a0842096c4dd020e078c096474f8392035403f4719882e0e02360c66117ad14062c485008d4313640f18fc68d1314942ac4159855a05622f1c6a1049a1d0437245df81fa01fa2c6c6e70d8112161a2837287a3119c7b342e989e214942544211805a3df47958768841f1adc0f1cf8b0a0d03b608582171e9903ae7e6850481c310941ef40379bba03ac070830106420c541948ea51d4e3aa416680ed006e00f401d8ea11cde13ec7e040ed9bba03ac07083211d4a0b341948ea9062a3a9c1808d371a6a03b410780330ce60ba42558491092a123426484cd1d5a3ac410883b507920f2c7598e6f09b2078c2d385e30eca1d5c35e874f1f76140c7508589028601347ee8eae84233c6c1ff420f81da377407580e106423a9416683291d520c547538301041e0f2c0258f5f05fe3a8426a84f31d5e084436086e70ea6185475884af0b1a140a108c2cd00960bfc2798eaf020e135409581851c61083e2ef8ddc81db377407580e106423a9416683291d520c547538301041e00cc174848d01da39bc1e5900a841f12146ee41e78eea1c62070cddd041e3a8401e80eb041e3a8426e900f059e079c0708ea91bba3a8c72382111cde0f3c1e8888f1d4a1a243b0488f81d63df4344c7510e6a1a2470f420fa01e083c0708ea91bba050c7f34769858a12c47e54761806603ac69b8d350a0e3f4c2558ead05d61d847ff41e781c23aa46ee80eb041e1da47998eb309b23f14031888f00963d7c7ac8ea103f2041c01e812d0d821b9c3a981e6911f3f140758f331d6613643b4820f01c23aa46ee84ff1d4e0cf401f8fe1076e1c144478aa10e6a08d43a88f591efa141c0018ea509560ba27e2cddd01c23fac7544f5f82863ff2799c769041e37741098ea31c8e3d6401b804b1ebe3a9a751c0e11d5202ec6ee4769842239ba16ecf27057908460708ea9016a3772107c0e11d523f8c6ee418d8b5610b4035839e81c33774075900f01c20ed41e483cb1d6639bc01d80b31d46078c806818c83c707e41028ea102863e720c6c4d90ed103868078ddd1ff2038401e900902863a82070cff9201e377407580e11cde08440c68eb309b2078c7e48e4683c7012c0758f5903f2083c750810703c604b2108d00f01c239bc02582cf01d61a2c34482110dce1cd475087530d7e041c26e812d03f202a400385071f8a12ac25882e91d49082e16282dc81c33fe407580e11d4213740c68eb31f8e078e36086e70ea64044283418d8c1e3fe2070cddd1ff2403c69b8d350216013427d81431e6604e4056820b031a391c07081e300fd084634586e70ea63fe480782cf01d6042c02684fb02860bfc7998139065a08440c98ea51d663abc25884d90b1a14127fccddd202a3a8c7fc8e1f1bb93fe66ee8ff9202b00e47184ff9a01e0b3c075868b0d121b9c39a87530d7e3fe402590151d66136435b8fc51d4213ec17f501581d613dc7eb8fc509ae13747578fef1d41404e083812c8e03041c26e8700a02312bc30a8eb09fdf064c09e43c7820e0f1c0c28feea01f3a9c6ee803f1ebf3d7c806c6e70d16387a09ec0490216085c09e4f5f8e0e03ac26d82f28ed31d4c3b48f5e9fcf3ff47f341e79efa141c75284af1d62079c7ad4ffd82163ff2805c04b05fd3c6e22282ff001e0d142308f1aa01300f4804810b1d41402601e803b1d4239bc7fec20f1e653fe67fc8ddc9fe73ff438c4ff189b63f3a7e4c02100a53ea63a887351f913e0e7958fb49d571a2c7d485048ecf160c7b341df888a0e0a075cddd1d561d9c30b8ea901d60c040ef82cf063e3a942618f828663012c1984f839f063fae05d8e469faf0b3c02583d305fd1d9e75181df1bba1d9c6ee8ea31d5640240ef476780963fe233bc5a10a41077e75380eb1d56077c30b867683bf3a9c0ef867701d50e0e1a2842c83bf3a9c0ef8ddc86ff0dfc20f83828dbf12e41d385c08cef3aa41898ddc8bbf19dc72341df9d4603ac75583091d4a077c199c4c30665121675181df8172391a0cac77f0dbe0932076cea301663772075ceab01d606540258e6f1bba077c30b80ec83bf37740258484832b3aac0758fd71d4e34dc69a8ddd1fd63a8427386170c1a184c7548eb31d623fcc1db85a70e0a1cd43b385e30bbe07e432186451d5e13a40a685a10176391c161823b03be078c7f88195200f063c1344ff18b0a06d4296852502fd3fb6230847e9fd737740248e6f1fd603b2347c68f078d3fae30b8fd79d463a9c6ee9007090a01247f68ea081d703ac6ee4f9d82163cca7abc5f5043d1bfe02386fe896b011c25a86b68e0717d41ed46f7859a0ba2347c05f0d1e1c0a1d2c6f70ede011c1d2470183fe04b237fcfe10b461ada37dc34507011ade0838f9c8a7b148c29e433189da0b3c1988fc08b7b083413443bb858e08141dd8ff70b473f5c38244b59fd6) (ReplayFast.packedGroup 6 0x3ad419986850d0d0cce709801f0d1a064402e874f0229034e0958ebb1c26050478684dd1c660c042c786830de200e480982210ea2034c1998ed881a704ac75d84dd0ede00cc0ff8e9f0a0e018c25984af1d6a034c788433382563aec7098e3302823c3426e858f04421d4480885068283384c00f876f02563aec1998f0b02823bf427383131f1105063b784c3006605023b7ce131cd6408c7358f611e1a04ac75d84dd1c26008471980390ede014c11087511e0e3d347788eaf202312ac25984af1d6a3c4401a9010a01f134480746878d0e014a2d6c5ad038d4056235863c9fff00c426781eb02493f7e19686f69d5b134401a82ea82b308840ac402389b60c540118eab89663aaa296c16304d10bc62968162825704ac27a8e331d5a3c347ef81450b4201340248efd1d3e40547ff86831f023bf47098e3300720bc41dc8f0b0c2e02cc76c50159c260c0418490150a413ab67198e131d5a1a1c7ffce130b1e38b2756ce130d0e3ab2787c2b10c793ab678382210ea23ab22c7c01f0072014a095c12b1c26406c7ff8e131c5a142600f805282573ffc787812b1e1a135c11087511e0e163c284501182920794092500f806a1bda755ceab00a53ffe0958f0d0edf384c343c3271e0d0e4e0c2876e81d7135c0754141865e1bda09dc1410275051e0ea90208257051c0a68ed90256384c1c98efd1e0e0c6c1928ef11e160ccc1988ffe8727384c1898309202d04ae7878147028a3aec7098e2d003e04ac71941479c5a3c3c7098f07028e3c2c192900f1c2638b400f901d1e0e051c785832500a61a1c38a9019203e130c27685210b0e0e4a0a3d019203e384c1998e6b028e4044811c0b91db1408625d8114828f406480f83331cd6051c75a86170c223b640f981d314dd407e7838e2d1c263bc41b8831b1c6140660a38eb51e0e0c047098e2d003e407478780530d0a3cd410590211de1082e25e8e46828f3c1c1058ef1028e38b4787835906e206b42c88ab08417082c0a384c51c5a3c3c7099019203e4086197900f9dfa137e26f900ea03f06b42905019841638b470984d509da3bf4807c01f1f11082e7099011201e3b64785900920323bc20a3c4c51c5a3c3c0918003006a3bc41058ebb2012051a347c1bd0439082e2628123006239ac01a8ef10242384c716801f203e3b6480881e50d1e3c4477e84b9074e082a80fce6b0172384a804d0091c254076709901b807238ca80cc333017239aa80bc0b91de23c2c1998e6aa02b130c778412b89c200f40c280531f2604aa806c4df1f11402618d8f069ec34034709468f9c2602b405d8e9f06623c2a0a3ce131ec238cc0c0803900aa1a3c77e8e13028e3a7c05980b520123b620a3ce13028e0cc476c80bf1e154046804900f9c260c94783500d81764022173c32f05cd402e27d8138a013185c78543918e2a0e427ffce9f015e39aa7e8c04709ba12c41838fd09ffb1c6c39643a5874a1d2a7fcc41307b13fde262812282b31d44285413b89de131409d8139024a056409146d783fe04b21d2c1910229082e1d2820a86ef1b5c104437186e2105c1bb4f8389623e0c3b24feb9e860d14209837a8eff1dfc3b24fe7839201fa7f1c5c509513f8607281028dc31b143704fdd89f204e27ebc41d084a0e027e5cf2b0a153f262e782ea8e271c4c1794fc5884610ac1be4fc389b612c47e84fc188da03ba1c9c47907253ede23881029f670d5c7bf4f99888a11fa1b6c34506d93e2e2cb83909ef3111c1cf4f778e6a3fb2380c0430e013d9e37286988d4312c43504f659ebe142a752c4db1d4903ae179858f01d53d7e3a48f4f9f0234d27a6c5990ed93cfe25685950a093cce0fc812c9e3712c40964f19895e141a3b2c0290ec93ace25c820a94373acc50d808d17d93ace04a808f13f13ac604a82f49d5f16642824ead8b32142a4dbcaa1011e26da754c46d055e03ba753c24f04453a961798fcd0a17142c24085089d4713242424ea188de03ba737c46308fd391e1ac82da9c630d6454e477f9e561db23bac76d096200b43a58f3504151dbe26e812a8edb12c4282476b89e60bfa2d1cd350b46387a3b2c3591efd1d8e1158b948b1b163469a475b883a10941be46bb89861bda02fc05f0d7604aa2c6c7070b1a04aa3abc19309ea04e239ac4130e691d1e230855e8e8313ec17f473f89da0bfa39ac41706f90636791818c8e6713747e1420f89ba083a1e3c4df078d1cc60858f4e8777011c1dd40db8192036a073c0cb01cd18d63128634822b041408a40dd8192037206fc0c901bd035e06480d681b3032406c46f3844e3c62074c0cb01d10bd616382f48257041c095464b8c4e192a36ec6f30db91abe37986ae8d471bcc351471f8e821cfa373c7410e3d1a5e3a086968cf31b9c33c468b8dce1a2a33ac7350ce91c1639a87048e231d6c38847098eb61c22368c76b0da11b8e3ba86e28cdb1dd4336470d8eea1c32372c77f0dc91b563bf86d48e5f1d5c3b247158ec61c52346c76f0d1900063b6800089171d1c24544118e661042396c73108211b9639684108dc71cbc208424d8dca0932370c6e3049919b6370824c800319b400046758cea000233cc6790001127e24f855a9c3f011c7fb4ddd82123eca69bc62b1f6d34d60238f988ca7118c329463f8c5218fa339c2cd0ce519461668f648b6b18b42da4163821a))) (q (q (ReplayFast.packedGroup 6 0x17f62fe906e86930d1c1a48162a0ef0a5c83b5079812a0f0283bc295168d417e82f81f4a0eb3c5c15e5073802a02a22d7c5af095141c67a08b568aff15fc254506f8bf212a2835d06b17a141b62b885a4a0d719945e750698dd20af2833c2af04d1419604b906388b603a216fc2df09a5418625485e90266086a82fc26102fd17a62f485f3095141762b5856f0951414617b8334a08f11941c0502f85ee0f6a814c3031fe140662308d9481d70c34075500189ba4172201c40320513e0e1868f828eff0c643bf4fc3860e3f0a6d7c3451b5d35f62298d7c8a03135c2804fe5895e41427c3c2791f0d39ae13b8e6a872700f41c9420b804e082a7efc27b1ee13f5623086fa9f9f11847cc4d5d8512357269cc27f1a7117ae23585ea9f771114242468789da1a1a7d7c31f2001034e01680d29f3709f480c4e4780663f7a2d6c46d1c8d07860f085ac8b1b13342c64f93889e40ba3a0c04d0e81377601a8ddc85d30aac7b982e90c793dc622090469e1f110416e90469dfb10ec755c07304fe036a751c12f1f5d3a862318f0e9c8f0acc0774daf9d460dba671c08d1e2533866718ce1085936a60508ea89b3f3dc40744d958702105c23f4d8b88b6023c0744d7d87c63c826b7c46f056e18f26aec5cd0c71351e2b887609a73110c06e45eb8afa17ac3264d3588c634ae2f6864c9a2300cc77e4cf78aae18fa673c5770951333615a85730c9d1b7e2f58fe48d0b0adc23787610c7a15b47f24671856e3a820fdc24b052a0af40fd818686d30da41b5842c8b5b01942d6458d80660baa280c4ad0a0103ae02380ea89c705240f84481808e12021e3c047078d138601784bd022512260098f9a8903139c2c6442b81460f62198cfcf1e31056600f832702b2014a173c42304ba18f2131c231014d064601a805e828317fc111408389c61b7a030c07d03e9017e0bd8fd48057362c673802b19ed015601e8052805733342158423070201846ae8055003e0344066805f028204fc0a2858f1a72367c34284b31e6a064408a820b005607246b78d110066020a0a0c757009202cc695406180aa10ac2118381028610ac211819320160df202ac05f0b1e3e4c02a405f8856106c1b98301064e0c6c6cf86511add015602a80391a8e017c6d483311a56041c00f842b08360dcc12e82630b1e1a143418f3503223e0469a8d7d09e612048098fbb091213946cf867100ba1684030860d1a22357410c81411a72052c3438a8106b235ba0a0c42b08360dcc10581471ade050401982e68903007c215841b06e607fc1028d5d00ba18346cf87651ade3ab469c85991d550cc66a3801f00720cc42c786850d063cd47c08d351afa1204378901303f21382240c48109ba13946cf8daf111e0cbc7238d6e86630c3c19383251afa367c1988d9489c31a0c7c080d1019e34d46be804b0145017e0c284e100bd3aae19384dd1d5541762568504a017013480544df861e137a82dc3550dc941660ca8736a0af12fc2904f8780ee3e1a82ac5c50b69414e2e2863aa07700c481d4023807e008a828c4d90a0d413e3228c5aa09b125c2b0504b8b12140a824c35d06420b6a823c05b01b94116147844f205e3cdc2e285d0a0871b64376452b8c5e14ac2165041886e39aa81fc09b013e006a81ec4550c4e032421b86e2a07707ac09345d18a9214fc25445c98b921744254503988a6115462350378a1e0e1617d833482eb109420f83d882df05d4120816e81c311940708384a06b115422b8a14a0673b8c70183091de93e1e21d85bb0c6a3e1c8165031872e0efa817c28f0c7540b61cb83e70759405e2279016a05709bc80d4127899e049a814c40d06a20eaa813c5ed08ce18f2812c5ed1a6d1d9e2f68766a04704bc10f501f8ae6407a810c463203f0ad47a8501d85063cda7eac4cb0245126624c8fd48243132c09046e78bde18f2207c1dd0d9a1b4c0ca86e7081e0eb280dc15302e1406629d843f0c69405e1478f369fd31b0c3678fe8a02315d41c0500980da0eaa7f4c171049607727f3c5cd0c753d86263875c9e9b101c1d64675869a015a2a5c1290baa087a245c675091515062a5854109513aee1468eba9e2306f40f84f0d883e0dca785c2d506dd3c1e372871b06a20ea277ec4c90ded3bc61468eef888e18ea76cc6d90d513aee2238e9e9d6b1a8c3904eb385fa12a2757c06d03e53a7e2a78f369ceb012c7a34e6b80e2036a719c40906c938b629d89a69c271c6c1d44de1837206523b7c2750872016c03c80de8e9f133c090468d8d361a4a022c4c5024100ee01d868d008e01146e7468d807637840218dd2807700ec01e803f1ce91a1e2618fe8828313042618eee8257118c31e40d3874e3aca02ec1411c2638cc01c80d31de2009402982210ea204ac02e8f0d07bb12c4283405d9c2638cc01c814101a63bc4012805300ba1a1479a83dc825701740a08e131c6600e40698ef1004a014c3428f3502563aec26e8f0d07bb384c01286170c263c2c1ee8f10866713747be405d9db20ccc0a08e131c6600e40698ef1004a014c342868d01aa38b402a805d06b23c1a199c1411c2638cc01c80d31de20094029868503221dbc19980311d6a12f47f381148667384c3b780b31ef63a7a0a0c0d320123bc2069ce2d02823c343b7803301a61d1478884af1c2638cc02a801f00721bdc17284d1069e) (ReplayFast.packedGroup 6 0x45e42b382a9046645828bcc27b22ef43c45e142c3835e2b340d7891d22ee06bc07b89bd08ba068c07b8907035e29942b382c3034629940d58a5502a609dc1549161226a2ae28bbc1af1591436e03c90db2269459e2db863a840f3c547ba41839e2a1b540ca80e70306081a364c56708ba032c0dc82a10c4e457c0a987810d4e1b2432591670311458615286270d321a6c8b08194a2eb06e48af51738a6e3e1a891c4bf098e186a854c0cd215128068918a00a153113c85450c3853e430a80ac2ab202944660e38268a15f08e48574e17856e0334315828f2231085615b90c9204e02a20e3c215038d36ee6dd8e250176385a821c2952085372e2dd80791b953c8e2338f508b5f3c8c2d7842ca2e3154c8b7c5cb0c714456127863a8e9f1d3c090839e8b63033c3158f292229071e03485b1038d422e0dc8ed9853e3b62483c0c90196241a0b5c0c9211605ac06f428b851641ba88ec2a1223919562db8654a29b01c48a6516d9e2a362a8b5c1b90ca945a613681dca2cf0814074505187f641428b2cc3900ee07727c2c4f71f09458e03b902ca2c31e0436481298c96175409450c38d521b64861515f82a609d433650c3837208a48614ea3846a3a8a34bc69703b944ae2058f7483a308a40ee416d8d8619b40e8816ca0ff41fc6438b250a7232ba83fd12b0a6a41fa895d12b1645414e1469052a2bb089c83a515b851a09a283dd07b1529456611a821aa087089c8214d398996156232ac2771a7244d22fec2b108d617f42bb86548d9b0adc31580cf1e521b3479b50efa00a39aa369c22904111b362a290ee8cff09dc06486cd0da6065433f84051cd5455e0dc85e2a2ab09dc03890db1cd517f623584a90bfa15f432a51538386086a38cc4130e3145461ce85b49f430a8488e85db012a3e8288ec4592239453e17b833ca29b01dc4c84cf7851a33da8a5c5f50c41448689088d48253092c0db81289a7301e469c51498a9a0e7a8a3c295053630528a2c08f0185450e89d86dea283197c4d2513f8cbe322289dc44b227544f6141863aa277154485ec5cb073d3f8e15890bc8c7f112c31f863b0a8615447f146e189da12a20e9c44b0a9a12120e6c65f17a505ae0e981cd0dc205aa845c2752275406e80d908b1ee142561589094a21b443434e513b8d321a7c0ca86c5227504a610d8129031144ee12581cb02d51a5e34b86d2a2730a6415e51378b6e1872821c6f320860af289ac277087a01e406d5065853e4192899ca7704522a1a86dc69d0da2076a76cc09708b6082476c80e89a733cb40ee45c3888609fc86d8d388b7f40147ef457f8b86120c2df44e389c607d22bcc5790afd44c60f8803103dd44be22e82a701d10be628782f9067144b6351872aa17f42fc54a5007819e18ac8038760a25714ec642512988de449e1a285830701449614a82bc9d5f16dc7575123812a023451c512190de196c46d415f82be19d288fc4cb0ab544762ed864aa0c306f42e785c720c1400e31790028b0315ec2c084a88037027404c801aa2370a247f351199e52445e22780cd202e43bc2928760a22b112c31f854321dd444e1a28571070144461cd842ca21f1aa4886c69501853ace1c0837f06963aca862c2af21891b9e15886e6a21707b426781f0a1bf012c0545067837a419a31ac45b07ce437a21fc43f0a6a18d2091c1ef0996048a884c3f305ae0ea4883c40d06bd441628d85a4a207422c0b8510189961de287fc46901dd43f62f7821c9c4f14e471350db8d46436a87dc2ab210d43e62b6864e82df1a7c362816ea1ef0e5c6cfc45b1b3d43962bb90e48d1b1a3406350f1887a43c287ac43d21e709c4878c07301b543be3148d6f0ec211bc27890a8a1db01cc81650eb810e16b2874c4f50b09439e2358f510c7a15dc2fe50e58afa172278ec27f1e39438e28d8622a1c30e642f385c7038141f62a0907d0951437e1cb8d9ea1bb0c1c6fc50db8ef618d286cc2f708ca0dea86bc07d03d9339e23585eb19ce3d4286aceb52059434e32b88dea1a31b5434c50cd837a4332867c5d50c9543362f7821aa1970c0428346918daa1a42864c5ef1add431e16a83aa9e430f9c79050c58bea028410e50c3811a0822860c45d1ee942fe1158a868e6311bc15b8730a17b17fc32a50bb8512428285cc27104de24d285bc54f1ab9090612082bca16b146c19e50b38bde02ac31d50b18b9a3e4a857c5cf023607ca342c7610ad21a12856c2f9066d05860b0907ca1570bdc19b50a99e460212853c25b02fd42962ea8d36a14711ac37d50a18a9a18fa097c12f0435427e17b837ea13b0b5c1b1457588da15d437d509b821e06fa84cc35d1d7d3c362098f0c830f032c78a86c7030e065284bc4650df542562f79014a12711ac7a850918b061d82847c5170b9e187a846d02b21171b1434f50898562421e23585711ea104e6024813889130ac40de851b1ed2158c2f782030ed215a42b68d6f043608742448f9500320292842c51f1fed40be1fd902e8e631cc402480ee98171994840426184c2094c0f74a019816023c5004817887618d20e0c1c10b69020e04180d2824707bc0f880310245204e40988170951420e34b86eea103233c46984a8a0ff14dc5864f698382171c7b443d18bda0f4283ec34b0a5d06fe0df801aa0f7199456442038b9e186a0c3c1870406039a837c44d01c5)) (q (ReplayFast.packedGroup 6 0xbd601e82cf0c5e18b431581091c0e12a425584cf05ea34a436b86030792347a36bc6d71a65347e26e803d0dae141c68f8d311a4e37fc3a54d29816634a26ffcf351f5d0bd6316862b05ea369c6b68603063e0f246c942f58c5a18ac19483211aea35ac0ffc3c90c0500ee0a5826504be08647da8e070076378c0ff83150642359a0ffc307198900ee01d82f51bfe332c65f8cc303fe3c6a6ffc0b305eb18b43158d291a66348468f8dff0c060ed417a8fcd1bbd346e0598d1a9f6b46942788cd51f3b02cc69943078602332c1838efba01e330a769c4ad20953b2632d8bf49d8b34ec68e8d5307763592723c4d11c8d3afe180900e9c2313dc1e986029c0f18bc3168109059a13442544dff89b6137469f4de39af635b41848cca9bbf12c41838fb48b830e8425c85c083af1374283408383ae020a3afc29904da06e415e81830dd11ad6039910d21e115fe14484471fcd130e155863c87df02347ba8229221d0fa6273875e828f0fbc26184bf0c16051c1f48ee90b2e3b821f4c60b0c1a145c25f83ef1da6051c76483e90b2e38041848ef3111e02cc74743e99c160c2477d888f01663a620a3ced307de0fa428c84c3097e131428b860d0c0a182c6f186b50afe0c5c70380371bd200bc1d081d523a2051a2bfc6050c1a12ac28b84c5098614641f483ef1da6182c25f8de30afe1ad42cb8df08d6b0c9418f80bf1d7d15fe2bf831f017e3b0a2bfcded1c22377c6fb83a103aa00bc2bf81158d6a04526f1d1dd1d8a37b46fb86570cca0c1454d8dff0bde223c53f8f9d1bb607fc6f14ec5863e02fc76251dd8a6a198c3328a8f1f9e2a520ecc1d91c9d3b2676885971d91476632f8bd89da70fa428c8517151a3b4c1f78519097e145c3028aa7073e111c3348aa29da70fbc1f485190a2e19945464ecf9d9e17d42f78c689d9f2fb42f68bf489c3196c63943ef8c16181428b8515097e130c28c83e907de47742708a9704563b4c54444e19d9e181430684bf0986182c28b85150a320fa41f791dd184a317c32d91d907ce1382767c6050c1a130c30591df1d9d478604a86f2a3bf182c302860d097e145c28a84c30a320fbc8ee84e10c663b0c18b8ecc9da717bc32d8ad09d8b3b143198ec289c313847684ecf9da63b1418b8ece87df405c820913b073e111c552891f1576295c5588ac907de016c16b8e22a3bb146428a8acea3b70e2464351d998e617b463251cf962e14ec63d4f038cb2327a270c6331da50fa630586050a2e145425f84c30a3213841b8810123b22a945648f0307d22b0c2f6865915a13c0e8ec91cf154a2b241c3865915a2476c3198f02a3b717bc54480f703ee26fc0468e98a3b3473c29a91d90cc62a8c1c48f00a3b3195c3318aa3159a17b41f68ac0a39f2ac43318aae9c1b382c3198e0c89c3181425f85190986145426285170c1a182c8e78101239a2b3c5538acb09c20fa456285ed23af197456944e1a39a2acc5538acf071200dc7808f031dc23b2429c81d505ae13848e8c6b50afd473e28c85170c0a12fc8e6851523a2473c55e51d581b2474e394847aa39f47345658431154e473c567838d0baa197456982ab0bde409c5458ac508a641e61cb847b0e6e1c8c83c51d18c163f3a8e7c3ef1579473614186389fe710c42298ff32059472e78e900501d1472673590051b15471e14190a0a347144419a517184ee036a88bc28f222d433611890cc891308c4244515184e2468a820c28d22e115ee13b9040838b07148a841618af605827f4c2751fd13c3e13d8f0ea38b0fd41f88c1ea3870a8459e51c18bea0f525a6c29b052e0a545a651bf9be60c6470451bd84f603728d1c27b234546ee27b8602a3733f7c57551b788aa115c2298a3ea36b133417551b38532362a8d8c42108520e02763c46507ad379e02582fe89f713ec2544de59bca0c1c6f34ec19d820c2476351af8b9e46ba01ac03505c946be08f84d2a0fb12a40ae907ca35b123417f51ab84f6036a8d4c259049e07ba1d2c3a50a05469e2278640a34b1084214837aa34709fc58051a186423b82833c0cf20cd467e01a8370a33b10cc2188c2a96cf10cc2188b66a3371acc1718673099a07ca8ccc435086230f28cbc3f1132d46561f883eb186d3b561f88c3e9d6f39f476a82051d6d417e21b84330862261201ac03520bd45f6209917ca32715242a682eaa32304f41ea518f93923f7c47e518d85462972826c48d2099265621a84370862265284cd0991d993dc613e8f70a3173bcc77f83151c01462626482e28bf30ac42fc9152a30f09c413782731271461635280e8a0bf0a14019905ea307135c282518189ba1dfa8bfc435086630ca0dfcf29037e09a28bec41706f541ce22983bc801b0034839517b882a16d28a1d1352233401483241838546032c0c145b1856e16c20b7c05b0a7205bc7ef454b8bd611ac88c85431ed5062622e8f150efa1b1c074864b0312021c2a5513385360a6452251198c7e450c845c24f0c79406e02d853920350b0e0d78a77035e0b0c23580f70556446431e90270baa44cc4de8a8721162b028b0c2a31b15446684a82c29ec3033c88c80ee920f3e4c7b090168d93131c2ae42c381f60b0c0d78a7685870b0c07b81af0356068c5648acd137a295453286c9150d0b0e07b890705862f3c5e9895501ee27bc22e81ab03462b8c59a827b02a6) (ReplayFast.packedGroup 6 0x181c0ac41eb85aa0c1c041862f0852106431481eb1b4205ec1b78560860f0c044478de283d7369425c802519ca0d7416d86fd0d16163c67a4083807a18b4315848d099e0474268811b1b4a35b40418d7b1bc6139c198901303f207ac30140839ada369401e862d0c56223c1e983010c0607e41989013090e020c18343318d723cd406983079f4a343a107c0530602403c6f141eb879a056605f8d92825b01040a58cca81d718bc31682cf0dc101061c9803b01d604b465f8cc302b2010465c41599fa2331426e862d0c5605643a486f10d6e404c66a81f91c2105667e88cc5009612c426e833319920f2c0ac8cd5041e140c18087010ed633420acd0cb111d04b6075812d007e3f0c18a84db02b207ac2854159862a00fc7f8412d81d60e4c01d8109025a34f401e81591fea1bc43a48307064e35a2183c4dd0e6607ae7e985870d4235c20accd670c5a18ac6ba815907a613dc44784ab0c060c04799412d89620c840968f350e96142c0eb85870d4235242ca8d40825b00ec1c981eb060e0c841dd83c9025a35340698cfa825b0c84258862d0c5600f409681f901720cc468183cd23750eee258802506420b6c1a7803b072607ac183862f0c5204240188063077600f405f812d03f2020408d81170ac212046bf848319b91206317842904ce108420c82cf21be3e141e58d9c8777018c018862f0852099c2108419021234fc6a782cf1f0a046c0404307864212c412f82650baa136410d85070e961d2479a86f11fea34fc6a6804b1f5e034c6a18cfb07963d620f5c321096218b431484cf03d6136428387490de23fd425641eb899e18bc214862d04ce108420c8629021207ac1678f85090107ae6c280bf0c0e35e20acc62f0852099c21084191aea359c1678f8481d70e4c0ac80eb060e07ac1dd84b509fe12bc05f8d9a89ff0c540eb8751017e08842c78cf2896b12d42578cec896b0e4c0ac80eb060e0eec18a8f5f03ad07ae268862d0c52174c0f58331817e02e4686430782b203ac18a803f09a20e4c3168629060e0cc46a684ad8ba607ac25643319c0e135419844ad817233ea183c0eb02b2381c18384f10c0e0c5470384d5095a363c1e38cf0895b0c547a787491e3236c426f8cec860f056407583151c0e13541c98307095a36d47af8f18895b134431686290903174c0f583c981723462183c315096903ae0ac8393197e011c18380eb201e0c043038cc719aa166439940eb9c0e334c257900f008e0c041078cc719aa03ac2788cd0860f381c66483110dfe33542788cd10e023d920acc4ff02b20f24662415987260c1c2408d3f007a35dc0ac8cdc890313fc1e4c4d1059a18bc2148267084210640848f850c420cb480743bb817e350a183ce070b0e1a841838d3f1afe00f425685891b0213c46c28ebf041d0c1e70384d1059a18bc2148267084210640848f8509e60c1c6d9858900b90c1e70384f305aa0eec6d58d4b095a00f41078329060e391c05c8d148777162405f8d971c8e02e46894393998234ec1dd8d511c0e0f246a984ed09e635646b086bd1c0e13cc6b084ed1ab212043a486f1072633ba240ce0709da356428583271aa90f261dd8d511c0e0f242898d588793330469d803d062a0f2475243bb9a760eec6a9814b1ab212c4660830909ce00f47ed83c98b0e1a842c98d5e830318bc3158585030212021ddc62f0c5a042416783bb1ab2131437043bb9a76042401d8cc1007a0eec6b284e5059e0c841e484f31ac217843b686bd8b0e16243508d5e8bc30c8401283dd807a3ea21e4c4e519820094317862d021212a42658d5f0bc21d2c79a8fb31aa90eee167862f085218b41338421083218ac44783d309ee3e141808603095614640fc812d1ab100ee316825f0c56099410c814b0076330469d8d591a3a13741dd8d650d7a1b5c6a883dd0e5e354c27b80b50c060f246ab472f89ba00f43a486f11f023ac470f46d79c0e13c46b0842102120b3420c862f0852099c2688f851aa633040a58d590e5e1b5c6b1472f895e03ac6aa46d7816a181c6ab46bd86420c546a88d5309ee381a1ddc03b198234ec68e814b1ab23f1c378874907761af41808321201e354235ecfe51ac640ec0568cfe8777052c01d8d591a7634747e386f10e921374660817b0776357c1938f3e8bc312c419085068777052c01d8d591a7634747e386f10e921ae479a84dd198205ec6af8cd90906178418a8d5307763b4c6b045e1895a34ec68e8fc70de21d242ea84dd1d8a14141dd85891ac1120e00f84ad2091010e1ae82da8077052c01d80431a5200ec02186d71a36120c35084d900863fd437887491da632f2241c4d90086161c68f850b0a060c9c2418d4104023fd435e872f0c8a178268fc7490de23fd468d46d78076010c68d86d7007a1ccc19380b31a4532f60598d2c8daf346c2c386a109b200f435b86f10e9202cc6978d2d1fa61654190831507763482350c62f0c521b5a1ddc4f31c0e35a2183cd791ad636642798e068087052c6658cbf197a1a84021870119a213cc66283070775010e7e386f10e92010c26e87330a060c042588efa8e0318bc31485870b12333c36bc17b223d1a867038cc30d420bd618c8cc68077052c132825f043218b4315803b05ea332c65f8cbd19aa137438084f70de2381c301874919860f247be8cc885eb346c17a84f71f39)))) (q (q (q (ReplayFast.packedGroup 6 0x4240228ff7001612a427584ef00c6361469f8d831fea07946a9405f8c5e18b427484a900be2292069c02d01d6359c2628029032e00ec317862d0c56042402380d319ba36041ac805f095213ac287904f1b09020e041802d01d63312041c02d198a00a40cb8083024a333c6618047030232dc2c384d70efd06061678029032e18bc31681090996011c254858709aa13cc3bf8cea824b020c0cb810780623682076c7572361020e07680290076007c6658cd1198616541ab810701063cfa083cccb09ba32fc026875681db00a401d8ccb1986135c65b87651e6a1d2c79f406389aa13a427584ef1b02361469f85230b4e041c33740559f1a0152014c197005200c46c640299ad200b46bb80eb1b1212c401d80291b1e03b42804029805a35dc0758d891ad212c401d862f0c5613cc09285870b0a064c66f8d4100c600a2092c02d1aee03ac6c48d69096200ec28580ed8e963cd409240d38c5e18a42ce855880bf146c44440478c5e18a469c40318c5e18a402f402d805a065c31786290062017c6b84031805a35a40cb803b003e00c454e804386b6336a018c2210076007c08484c500620bb4317862d0fda12a427491a4806313140168d690076007c317862d021203b4018858b1ae613a410081811a7900c628d87ff03fd00b60cb803b003e18bc316810901a600b4262803106ae099454e4031805a13140698031032e00ec00f8109008618443098d87017a3552021c62f0c5a18a46c88043074e099455e87f50a6a12a42878aba805b034c018802d032e00ec00f862903c6133c12b84db008e36441d38abd155614d43ba40479f663cac02342579b1236941ab83a71555078e06984b7006200b40cb82c70076007c317862d0c5218ac08481e304ae36241ab8ab30fe61fbc55a82db156214cc25486f50b1613543788da30cde3e542788d451b4e175c70f425783c6034c0cb801f04ae0d5c2ca8ab084af034c25b803b19be00a479a874b1bbd078e0698031005a00ec2c381e301a6065c176803b003e36241ab83391539078e25b84db0a0a1d2c79a8fb3024b00a466f40d3832e18bc31480d31b1a017e265805e81db18bc316825681a700c40cb82ed0076007c317862d0212034c09284cf03c6099c1d18a9f0fea03b2133c62f0c5a18a46cb8d930ab2095e286851b0fda12a20f1c4290842106421384db03c63e0c67041258062034c0cb82ed0076007c12b8ced074e0cdc54f40d38062065c01d801f024a034c12b8ced074e2a7c3fa82f504ce368217ac62f0c5a18a408484cb19ca12a4287855884af01b400f825708320d640718aab00e6245a069c031032e049401d8f831bbe034c6764125899e18440928f8319d218bc314805e824b18bc3148da100bf05ec2b0404789b616543b64031808e065c01d8125198e00fc0128cdf006236247d48dde8063007c7ff8d91006200ec317862d0212131402f8d8d06ba0994021405f803e017a132c7f303fd010e3148633154d00a60148042824b065c092835706b20994133c4c5007618bc3148cb719d200942ac859d201a33aa132c35919ca32dc01f90291bbd08861768338824b04940cb862b003e2ad43148ab300762a741fe8659155d049600f81970fe600ec54e82ed0c5e18b40848335098a07fa023c19705da00ec00f8d07024a2a740238aab066e007c3148ab300762a7431586151a2e16ec53883fd046e085a092c35919ad011e0cb8d0704ce011c68681250c22343c7c18cd6824b341c176803b003e18bc31682570c5209940848d1703e20884092800b095232ec19c8cd709be13a468a4267803e095c31482650996133c8858d131a2e0d5c5558ab30b7629c2023c2ed0076007c12b862904ca04241f08047099e13148858d17066a0882023c3e105da18bc3168421084e011c1ea8d19076e1fdc55080eda34612a2023c2670772011c67c84e701da33ea133c3e105da18bc3168421084e099c1eb80ed19f60bd41f48d0f0e0a1d4419942f58c5e18b427584a90fea18141d08d1684cf1fdc55084a909d60cd2023c62d0c560ed41dc8cf901da33ec02382f30b461c140fc87510c060ccc2758d0e842f3d8c10b425f9e6211ea110caa7153e16ec53742179536083e54a865915310806317862b032643a20ffc511095100ee18081ff0d6600ec100830f061235a2100ccc70606330a01dc30103fe1acc01d8cc51ace0c6c6bb41ff8602403c0cbc42908320dba01dc197007603ac18081ff1ada1acc0c8c01f085210640c8837283ff0c9c01d8301201e35a20cbc03b06023bea01dc197007603ae08484c501d507ae316862b09ee07fa0cbc32105e9034e79580d282b300947d9412d8c5e18b416784fa82330f3408c401f827e007a08cc62d0c5613e410b8602803f052400f408387221d32031cf2b03ad01061ee85048077332c18d8d88803f097c132803b07260104096814b1a8a020c10d801f1af6018c807832d02b1018e16780831b4e080431784290c5a106431581091ada018c0d4811902f6065c2548da106ea3394279835d1682368c5ff856717f5018e19880632076187c1e590de803f052c020812d00760e4c6a280831b4e3fd435f82ed044200f4672801f041d020e0f58d6d1d7e07ac6b68e0709e2368c210808302121064317842904ce0b347c283071af50cc605c8d0e860f0f1c67a41eb83d6) (ReplayFast.packedGroup 6 0x178616b835e8baf119c32645d19e822d222e4c44f202e3e4c29986c88b830a642d3d10f01d1168e60285ed07f23f3c23f8bfb082a11241ec8fb912c63efc5f8807305ca3dec16b83f31cb1167623184470c7a02147a84215887a01e410a4595811e18d22c9c71b0d51163e2be85770949082e18d820a8b17162c32b865f1531162e56986651535162654b8ad10cb62b3a2c0c7e70ffa197c402436788d60d9a2bcc63b0826106c31e8f29099d152e3ad8fb88063009418d80308a7b14f42a0c541152e198c54c45418cd2199c567453da0f62b2a299c28d20a6410479b8545094902162788f370a4a0212291c5ef1d41144e29284f30949143e1fe851b0c31142e1cb8453077d142622b918508f5141e235834b0aee0e02282c4cd0c81002e005907c8a07002c84d41bf801606fa280c00b0a95006e005801a89ff002c2fe44fb801618fa27cc00b20c113be005858089d7002c2bc44e78016439226fc00b1d65136e005905c89b3002c67344d78016439a268c00b0d09133e00586de8973002c2a044b7801617a2174c00b05d112d6005903e895f002c82244ad80161742255c00b0b9112a60058f9e810b002c04244a5801612a2250c4671a55126e25f85588417082c7c6850881c3457c37540d980e6036202fc2fd01c1015602f8054892f125c55c83eb156d125e1f883e7158112368ca848c8927001c7de435d89260d7471283571c450d761ad835d1dc1124e7808e2b06b23ba2246cc3907ce3102245c3f1163100be08284bd005e122a243c71b0e1d120e2fa8420859f118c326400b859e002c1bf43cd85520f32240c27b21e10f36117868e85a30a9c6c541938556193a075c30d064e37ba005c0eb0326002a166c39700e6100c37241159c2a0d6471c40eb81d6198408a81b303621faa075c11501d606c440341ff889e034a0f2d075236506661f881fe824b11ac2af4115879a045416782d1059a1cd41b74115859e0b447c781250942126c0f284610016104c2c281150942124c80e81990ab910a613d901a884f10dc1c94421846a408a1f4c2710d690f7623883d7a162040a1e6c46b03c90f2618a8df0878f182c6b743bb8576040a1dcd0f100e61a321c8c3eb072246ca1dbc27107e211ec39490f0874f1a6c87843a3856e409a1d0c07707dd0e4e23d87290af50e46352847a86f70a8c8e44375812a1ad219dc071018503ae16782d108d603aa199c54d202d0cb6146854f0c710c1e1468e9e8017002c0d887fa8443093c8434215a26a3ad41d6401984ca3b046f54013a366023c887400b80261eac00c90b10015006600987ab11a62364332830680170a3c22780190016034e04080e28027034c469833310e6197c46f866511b20354009833b0b9a0a2410a90b310a50856199887311a6199446c822b052a09c4110911b085e0b7406d401391a60ccc439865f11be199446c80d5066621cc110801900260cb408182b72192085481388531c6e0254461432d845608b4429883d037a0b6a069c4a50926126c2509081066603543fd80d30c1e0dd419688de86eb0ccc32f887286770064005807a866706bc3fd43318556409a196cd6f02050886110832d059e1cd2110c2210f550cb603688b300ee20f414380e2860f03ec43940d3859e0b3406988930a3e0cea182c28f01c5095e140825685eb112c88d42db8b9a07c614481f084cf06f415890fc84cb379418a83211d79095e0de822f03e108660de822f0552086208bc239022e07ca110c0731165080615890cc83ff01cc8ea41eb888e3fb20f2c2cf05a20df20f1c4412391075e2238e6e832f112423f4193859e0b447c74191888e060622f847e822b045443d866111d50456334811482b3089489b412d88ce10b2092c4a10936124c25281252102434c46c4125824a197432c88e4824b23ac33188f0822b197444240d381a60b3c16681151be637ec1818e00822b0b3c1668115061e0c6c76e4115859e0b3477083091de5034e06982cf059a045208cc32121b9045608a8def061637c208ac317060a37e2069c31f01a5041e388835e81db1a7438d83aa81d715c41bd40d3859e0b3419283131db5020e24684970ab9018e25d802f022a170202fc07700e2246202aca7300e62442023ce6701723b42022c58d01c5010e79b9017088e040a01ec447227900ee2f883d4805b2b4432c8ace80530354081401f803e0644756401f803e00b4014804d01d900c602a82da805300c401680eb010600a401d803d1ada009425b835705b61be438a8f8a807b00c40418029007616540228d3d09ba00f480087490de2404c02181f9005a03ac0cb803b003e18ac54e8ab5067e07ac6ba85db07f62ab2022c03b010600c401485951f960562018c031005201146b8835919d100c60cb8030808b065c02280311ae1011601680eb032e041c0418025005a03ac0148045067e065c01d84b11efe3cd43a5805f008e06042c3918280bf12c401d805f03ae352202fc02d010600ec084812d099e36b47f2805d0c1e046465e8d5e808b065c01d801f153900b60148197005a00ec00f8d67008a0ce47188cdc808b020c0168d67004a00a40cb803b021213140698d7f096e0d5c16d86f90eaa01140b280631b02165c02f40638b1614f2022c02d1ace00a40698d7f06ae020c012803b096e0b6c37a86f1098a0b1400f862f0c5a)) (q (ReplayFast.packedGroup 6 0x129c46d875111a910ae251849d092a129c3c641ff894612540ff81ab035a10ac2ac855703fe06b40d581a70fce1fe433487fc8fbf09c416e90f48857128c24e8495094e3d54215878d8eaa21bc60588d483ff14c425184950fca15742b0859f0e3206cc0d881a50fc21f7c3f887e70fd61e34147911b03fd1fae02d908d1fbd1f9625184951e86112c38c859f0ab51f8e4308141113d1e5e43b8797101210a440f47d990ee21bc1c588608fab20243cb805b10c11d563ea86670ea91f5643e866911c1013602691208edb1db4476865d11c11db6331865911cd106620c841b1e511d5e2b890a2809b1d5c3b68880803f013400f47cd887a01e41d640a9851e469a003c007000602a233bc4e9098a052c33b46df8dbe0872285c01b0b5913e617b8702884b08c427c441f883e1092030c06100f504ee1f1850a81b310f406c41198632046200fc01f027510ae146842a84cf08c413347c78cde258a0c4c2a5031105b613a816c82d709ec0b54187853a061a11fc629215107ee11f81fa89f30ab427c44df88ca137a01ad1890069002e26d800a8f8709b482147bf856e401a366c28d0d99135e15884d68f770a0c15586348f6b070c2da46358c6a3dca3d8c5d520291eae143906e8f3f0a648c6410f821a043c31582ab04d11cce314915a8e5f1cbc39944bd897a00c23b7c29922ba41923b2c227037245a2215c10d021210aa382c28d02fd1afe1138f0e884b10941bc83d48d731d94440865d10ed152e17b854a8aaf15fc03d442b8aae05fa110c2710882036a0a0c22107f210ac110845f0e0a01ec35f824f050a1ae40a0881b1f32229c3b788590f1308ac787476f8216043c2fa821a8d7301ec21586bf049e088432d8665204e239c0d88804885710ac35c414185320a6c14a87d911da050442c46b98442117c008801700f608c407c80a307b110ae110807b047217b435c42218f1210ac23187050dce03e4110879f0c7a17543b786650faa23142ca88b48f3f093c03d84630dce1dbc2218009002e043c084807d03ea16dc33287d5118a22d4039859280c3118c3cf908b00c11e7e004801702121eaa110c42b04421e7a3d5c07d0c0d1e7e03d8009002e043c08486bf00fa07d43048d3680c31afc0048017021e042430a80608c0f183c30381f28f230e5c10a478988562324382852310b208ac14a8271057a1ba478a91b301f21f62215c42b0f12200432f81b111c11e2632d842b91da20140d8842a8e0b1ec43d587ad0f2203e43c482990cb61ed43cf8d370e0a17542ca47ab8cca1ec23d1c28502fd1e4633387a68eff115c7ba4141855e042c08780a102811dd622591488edf0a6414a87be8edb196443e47658cd2198447347578cce19844764305889e0c120ffc009002e07fa3aac66310ed1d4632b90808e9b146c828474b837219b43538f748bc7178c3b747498e92206c40c853510191d263a488e10a72229a3a4c53b0a6e228a397c42b0e5e23b2399c87d10ee195c440472f8cbe238238ac5db1db11c1681287a28df315c480c46d38bb6096a297c3e706e910ae32d866511cd01ee07e807b0e2a01ec07e879f00e220d203dc0fd020203e403d879f01fa040407c807b0df220d443280f90f9a22e414c80f90cb6110c8e488ad0022005c22f83f908fe105445e85230bda10aa03dc6f9002e002403d852f0f221e5c3c487b1053210ec2dd85930cb619943d187b5204a1eb2297c52f105a1eec13890f505321a6c375870510561b4c15e47058df22104291865b108914be37c8277226a1a6c37587050b7614bc43e91390fb11c1689a869b0dd6125425386f90ba6004400b870501463914397808d0d6e1f0a397c27710921efc11691388e0b10f489a869d0e3640b434c8f150a461c1443e88690f8622041fc912f1cd202d46e54705845a394411a86b98d72200237cc1eb07f20ff437c83e10e0a004424e82ff092a002437b8017010203f437e871580e601dc3c847059062223403b810101f221743e38701845a004a37fc08f0b811bf637e86ff1cba0c6c72a46ff86120c3c72b46fd9b8236fc1818dc28df307ac1fc86f901f21f3237cc8ad106a0f8422d808f01fa04043cf886500e2180a37ac3f305ae1bc61ca83aa8dc30fcc1dc46df810e44ba36bc3a70d4d1b4e114822b10591b2600b8009019a01ec3c687e30fca01c41148cfc8d7f002400b810f0212435a35ec463203d1ae632d88048a5f2104116887c84b706e436942538a7e096c7a88413083e3cdc129852e84b7093c12d8f37082e14ba2fdc5fb0bad1ade113916a8167012c39a40af815e375473d80b91c7902be0578dc30166393a057c0af015a37a2359c46505ee157a352c62508761b8a350c44100e6036416b869f0d3a1c4438d8361081a0eaa2d1cbe50cce30445f28a030cde258c2d18c0d23663014346c6a70d171a6c87a45a388c617b46b785a28d0b0a6c14b85d1183119be07e8c1101f62f9442a868516920a5c33086670cde306460b8a030a02113c1478f9317f6038c2db85cb086601b460285930bd23032342c0fd182203ec5f28f410cc23062337c0fd182203ec5f288550cc2199c60c9117182d193e16b8439076518fe21c91088c6b021431e45f78bf617dc252463388c20f661ec861f882a11fa301c22d0b81164e81685931b1517f617b8ec68bd317b42e2858f0bad) (ReplayFast.packedGroup 6 0x1e5a3ddc7a70f491eb607e83f907c21eb4457860f0f491eb63d680fd07c21e9c3dccd470e0b1c143c547ad8ab20f841fc88c701f21e9c3eb47a38f461eba3c7c45d0dc91e3617282e3000646b23a8cffd075513fe27f865b0ea20fe43c780f90f191e3e31382cb059203242208fdf0d3203e437284590fa11d461f085590ea21e3c3d18ebb01f21ee23d1c60f116d1d4607e87508f1f15643c787af01ea1f5a3c7cebb0f7203d43c744ff8c4e117432d84ff07c21e9c1fc88ae89ff032c1f082cb059210e4372871707f21e9c27f88ca8ab3197c2ac476f8b6e02a22c4c35f090e0ea22acc0fd0b12111c2ac87a3069e1dbc1f082990f4e1d241fc911b10711e9e22d84011ede46ca2c4c0170cca16223d1c7b70ab20d3c3b787a30cca1eca3d1c463088e446c37383f90f261e5400887a48ab303e42ac878d81fa1e2a2acc78d0ab11e5e07c87dc8f1b03e433287db0afe148c3de87c1052a1d223b7c6650cbe1dbc454879d1156111c2bf85231066213411381b900222274813824f0c76195444d476f8cbe0a643b788ef0f6e15fc3a488468edf005c0eb85898b12225a3a4c4410e5f09c411682dd1cd5162645d83f30ea1005e00b87488ab303e432f87dc802f15642c4801701f21cbc0eb86650fb51d5639386ee8ea31d443d9455981f215623a8c60f117515663a480170fae005c3e780fd0f1610f42c482c5059643d430780730d3a0f9c38d87d10ab20ec23a4c589002e03e43ee83fd1fda111c32d87da8e5f005c07e878b0b120f84382c60f0f9d1bde04a87c28d93053419f46bf8b6e0ea235cc44708fd18d687583be8c1f0b1416585f7887a03b603980ed21e917a629885a48b3b06f4862458b89d61c941df45898202005c07c87c48ac31c8c38b4017802e111c2ab450188ba0a9c6c583e70b1503fe6c5886b21ea1e9200bc5c9002e0ff428080ff0ac22334231847f082e0e042b88101118e199443545618c4a032c16582c908b6023c22888bf0f42110c372858f0d320a7c291859c88a3116c06582cb05920f9c352858881ff189422480ff08fe114423188bf119a220c21d808f0532163a00bc5c907fa140431280cb05960b2422e8561011e22bc21d86e50d323bf400b87a48ac3117415383fd0a0218942b0858e8b930ff422f847f0b5f0bdc39a459d8f2a3bf4427458f81960b2c16484110d5e03a2280c3fd0a02232c22f847f082a105c2228449117622a43d98073020221fc14c82210d321df486c8fb90b0215942ea88ef08ba192a280c3fd1fda116c21788bb07ce100428087248b171aa433d84008b131c9420045818bda3ee22b0c42f1fd915662db85ed0a1d155e1fe8fec8a670b2c1638097077e1cac35790648a2701cc1d5450b88b6100439586af051e12741498d8a8a03116c200872b0d5e032c27582491b1513fe1f082c505960ea41d585b700e63e4c3d244fb9c261cb2200c2cb058e023c1df43af875e10041d9418187f206020f8c1bd03e113be73590d104b513ae16482cb0dc5139e22386150c1e18ec127812a89bf25cc4ba865712ed136e56e866115ad061e1398625053208ac0c3906880130aac141844b0011136626c8c6f0cc631d226cc65d0cae31b226bc0f914451346268807100ee25e2268c94f00e62eba267c58b0b1112e62638527005500260048634896f00243dd44b58012142a257c0090a2512b6004858e895700242fb408580120212253c0090a65129600485c8894700242f4449d80121672005c0090015125600485ae847f002411f442b8012140200dc0090035109600484fe8847002427d4419801210921b5c00909dd0cbe00484ea85ff002427342e98012137a160c00909b50afe00484d884ab002426b41ff801213420a0c009099d043e00484b8821b002425b410b80120ba2084c009096901ee00484ae80c30024256404d801212aa015c0090949005e2248fec802309b43b7400989461254015804d001215642ad81ab08561cbc7e780fd00c1002602686290012004403d8557002d01ee15f82c11e51005e251849d092a129c35c874910dd0046004810d009a128c24e84230df616140cf81a30b010026008802b021a0dac31484950216002400b84a7021211ac2af86f70d660cbc169836904ba095431e863b212a446c304814f0d91013601580110012464c015859f036606b425184950ac21d5c7ea804c805700ac08684850836112c03d842b0ea20b04087407b8012004424a810d090a1bdc225802b00f50436008849500120baa03dc1b3009a15c4882402b802212540048fa3090a0baa008c02b036206cc03d801101fa05043f3401180f600ac0d981ff093a00440268571204a169428d82ff06fd01ee01581b30362043412790870fce155c03d410d83fe00ac0d981b11e6e111c38c85710fce01ee40286610ff100ae0ff802b06e201ec15f82c10832407203dc10d0aae01ea086c10d02121c1203dd0171aba01ec43b886110121f543ec8e2680f7128c24e8495094e1afc03d8f410d721d2646d865f21011afe44f8669114501ee35f8829119e0a5c35c909500f51afe251849d092a129c33488250f4e10a4409407b90321eb441f86bf10a900ae0ff810d02120dc4015872f0eaa10ac7a080fd028201ec3f187a30f2d00ae16081ab02021d243a8802b021d1db62cc91808ea31db4251849d092a))) (q (q (ReplayFast.packedGroup 6 0xccc28d80a90669114607f84510a1613aa38ec4a1202e13cc2ffc28f0942108c03d85250949142e235844f0c5203347c990170bd617142e584b9094610b41698067060913ae47788bb07c6232c3cc879c896f0fc41f588bf066222ba228c65901fe11441f887cf01e6196438e80ff07e2351c33188b688a3199c22b8625086a032c27586a701f6220c1f58f7510d61da4425425590d60f8c43340ff81fe12dc32c850b01f603fc25b825501fe12dc330845089f70b1416584310755114627d806d01fe12dc22a86270a16219c0ff80cb08a113ee07f84b70bfe13ec32e88788bff142c07f84b708aa189c16290b1066602a43308867105e01dc68081fe89f712dc33080fe896f03fc285801701f621c407887d308ba032c31382c505960b24458865b11ae197c7c988d10b6e0ccc28084fa86f317fc7f1837907bd041e22784b681ff142c07f8017020e1cb43c9879d0f36230419888708f371e6c43590fb0cc6231a3cdc3310cc61e6a3cec8cb066221fa3c9c0170f26235c4658799a04a19a4471478b8f1623023cac66511a11e2e332878a8f27005c3c9866711811e4e33280170cce1e2e81288d08e5b03fc00b88dd0a16041c47780fb0e3b199c441458d80da41ba083c107202e1634455854d11d21c7407d88828e3b005c33488dc8b1b0a3c08380170b1a1b34460889d21421cb2366cf930d9a405a2c6cf93202e131c25180fb10d5041e00b82c505960b241a7858d202e3e4c29885b70a021c7436688c1115e041c463472d8cd2231a38ec34f0a02005c16282cb0592237445f88e9020f0ea41c581070e391b3626384a28b1b0d3c00b82c505960b2480b8f9300f614c405485010b6e1b341d4871d0e220d7c2c688c10a262372366c8af0a2622fa2c6c3870b1a17ac466458d8a2622642acc3fb206d144e2b684a08a1703fc3d280170f52142c3cc83310f6e19740d987ae8a17005c3d486610cd21edc81287ae8a03005c28088b108722282280c4310866226a0ffc2c505960b24218875081ff03fc04781ff012a021c28041ff83fe03fc047850a89ff22ec32c88be81ff07fc27f80fe83f707ec10444ff89fe1e84285c0f10f9d0026237800889ff0b1c1658453077e1cac35780cb0f4e03a412484ff086610d48978867117e226c45d84c988d6002225bc46b096d03fe00b87a9002e03fc07887d281ff005c3d380fe81530c14019858d05d6132405444018c2a18ea0ffc1ff002e10043e9848781e21ea20f8c23103e1114607887c483ff07fc22c840105960b1c228872320e60efc2ed8087090e140407886610f8914063c58ea90f29121e15d80fb0ab1114621882c505961c5c1d485b70cc219642ac8f930fb603dc43f42558cc221fa0ffc40103fe1edc00b87a90862114c200878b058a0b2c1638d6f0baa41cc392867b03ce1cec1d5847b00ee1e4c22887b3051216c43ce838b04a9114600b87a90cc609566a387ae83ff005c12a81ff08a223743ee8667090d114622880170fa6198c33387d721f61f12228c4510cc6199c6a380f310f1114600b8d4711a21994079887083ff23bc3ed801711ae10c416282cb058e35bc2ea90730e4a079c1d5806d00ee210c079887f0cd2238c0ff90af10050956228825501e21f72243c0f3110509562188453058a0b2c1638f93202e385c2db84c707521c5c39183bf012a09543e04451802e237470b87d28803005c16582c901961e9c22d808f08021cac33d86af01d20924396843106c31ea407fc0fb10e1005e080801681eb0b1416582c906c1005e243851301fe21ac00b885f07ca0b1416580f50f32032421e807307561c5c3908f150d4611444418efd0902036c43f880b047a111c3668d8b0f89114616582c90c4e116437240f5890e144c07f886b002e217c1f280f50f8a140422888830a1621fa3d1c4010e561abc6c582a31e822082243c10101fe219a1b0c43906c2121c1d545898a6216dc2c4451387f2144a3cbc2cb059210f47b384808a27040407f879711061e6c08080ff0f2e220c0eb887f1f9e218c07e879908821e8c00b885f058a0b2c164853506be1c3c433871b0a251eb61d187c48f47040407f845f0f463e6443147a3820203fc3cb8883002e217c1c4879ba04a21e23cbc10101fe3f3c431862705960b2407e80f90f321f14064844108ba1b9434c8fdf1016069c3f4451387e6144a2c5cf1d08863d9a2acc79901ee1e2a27fc2cb058e162a07fc0fd01fe13fc2ac879d0c1e226a2acc4ff01fa11142ac81810e0b1e9c457860f0f75156627f80f901fa1c1227fc0ff09fe005c222888707e6226a27fc4ff08be0f8423f44ff87c203fc00b8fcf110e0fb444e40ff81fa156407f8017112a22dc1f987a281ff03fc27f86f881ff03e43d68627053603fc3cb87cf08ba032c16582c901fa1e8422086e50b1e1a6405882208f2f1e5c00b87c908ba1ef41f9879a8f930fcc3e447bd84e2032421c862705960b24372869921e103fe2ac80ff01fa1e8a07fc7ad01fe1f3c3de80fd0f411ef622e80cb0c4e0b2c16484410dca1a647ef880f1d76196c45d40ff8f5a1e5c21c82cb058a189c1648705019611743728717075216dc1d586e30d4e1a6414d84ff0b1e0aec307808d01fe01dc3ca87930bea08c430e47ad917e1e5c3db860f002e0fcc44c479788923fb427fc3f909fe1eb446683e10f4e) (ReplayFast.packedGroup 6 0xf42378c6f11492198c52546f18cb2197452346cb801e000c040452d8de22b0a032cc910cba325200ac01500ca14b2355cf1503f709b4355418b80ee1d92073c297011a07ec0c580e68d571ba411682bc83171aac78a85d50d961ba40c5864c8f2f149c1c042538ae2421c69b85eb04a6093c2f2814100c245ba3cad04102811e3e7a08b548f17113c07f432f8bca0cba2a9c0770185127e03590de88e7154c2a2802a821711cc33486611955005e235810b0c7a051c2aa85cf002d1246248849e8e5b148c4cf470f9f9e30b2120c29b04811c16331899a8de3197456346d980ce3d6a0c5c565031507ee14c822b011a039c35586a91e2a1b2c36c86e903f51b9628e861a8d630a6c14c8a3e883b0a6420e402f80021ac2004c009005d19e600486788003002400046b78cca196c655460f85320a5c4ed458b87fa438a299c5c70b9e0b021b6c34506da10b416a86f089ff0a7c27dc08d09f301cc8e544eb888a0ff473744b7845a29d2120c29716f9062e120818a893b198c3338c4288e7311c32e8c42883b0a544ff43c58cb2199c6234367988a198465642ff995a198c65542df811a1422165c65d0cb232a2164c28d09390b1e29d87ea858b410412f42bf87e20e4a12fc46b0215095629881ef022205ca0ffd0c31ee9042e31e85e5057d03fe2f584a681eb34dc2b885e50bd6043c00585150b49005e08f82de8013002407a801709fe03fc00b843701920b2c164810b0c4e1154372871707e207fa085c0f5001203fc477810b0e421a8c77e410b801203d4477862501fe042c039858a8217005c07f847303fd03d607a800902161a74351871b04be22fc00b84b704a9097e07f8017086e032416582c90c4e1154208410b81ea002407f8017086e042c45f865d116e471c44d8fdf101e42dc7358836821703d400480ff002e10dc16282c9226a042c4238d5d046e446c2e68531089622ac7ef881d0a9e41042a288e907160d7c387871b04aa0f841f1861d0762233212ac0ff002e07fe03984fa8217005c1f880ff002e11540648627021503d600482ff002e220c313845501fe005c064886701ea042e03981fe81eb13ac00b400985fe005c07f83c50cc600241da8331204e12842f6879d04b20ad441085eb0856218c214880b2082129c03cc4a322f612b2004c017078a198c17f80ff058e0aac004879d115e095403c911b1aba08dc2e68f690826112c08584cb113a41040f9838b102201b402d80f484ab1cb400b400985fe0f1400b866307d60954004801704be0e2c1b387db0a66425442d4367a12a10ac3e585331099097e16380090f62097a163c255001221ac3e287a3058e21aa12ac009002e35bc2ea80f710d621fc1b3825504bd0d9e00b838b0856218a163c3eb002d097e07f8017086e0b2c163825f20e5002600b80ff08a6115c3ce841d0fa221ac15b800906ce3d0415f889d104641042148810883b0cc43d643c5878a107417f8d47204a43ec69b886b0f8a175427c43c5883a0bfc07f8017086e032416582c7059221e419888c708a6183c2ea8095078a1c9434d86e3116e090c87844f9802e114c16582c709f1183e17f901510f1107684a841c8adb186c28a87b50055107617f884b21f6215a055c5ef0dce107430780ab0ac615b42b48061217a00aa307c1c320a90bfe00b86690cc20bfa2f3c5af0c7501e6457807910711146314911b1aba0a242e684150826152429f8579028209642da864d0ada018203cc01701fe44d403c869d0e3613ea17fc2ff08a20bfc00b80ff01aa22fc45b872d0e0a1ee2228c8bf094215c445b43b18be2179c01542ff802e03fc1f8860e802f03fc00b82c505960bfc46e845110e20a6c13888b1087a43c4039860f0d3a1a6c1f083f30e361bac44883b10b6e197c468851b0c46089415e4451802e1144458458f8bea0f322c5c0ff01920b2c164858a88a303fc00b82ff11ba189c06480f70fa611743cb81ab10290bfe00b8799002e0bfc46084510fa6116c45883e70a65114600b845111ae35bc2f282b701fe10ac15f8d471e82228482088d1104e10a440a4501a22a421a17fc5ed08ce005c31e85d704b2093c15582b510e2209c17f801708a2235c31d8415089616d4450863901fe005c22888d70a621fac40a855309590bfe00b88b101fe17b4233863d055621c43b488510bae114446b85b70d6e0bfc41d44878ad2094a228c487002e11444388d470f29121e00b87d308a221c4243845b0f15121e00b845110e20a6407f84430c4a163c332909511a2214481280971181114607f84430c4a032400b82cb05920cc446080f70fa6116c37186a7002e0cc446090950a010d863b98f9a81ff005c22880ff11620d841f388c086c3114400b848711ae1e3c46e865b06c11e3e00b8451090e235c19890250f2a21c2243c01708a2121c07f88b107e622441f386b3118114068328850890f14042288017090e1f4c45887a90f421e3c28588dc8f1f032c16582c90c4e1e3a3d0cf930b6e0b14165871707621e6e0368304890f005c22884868f334254428479388d2042407744f9812e41947b783c488ef1754261445188a203fc1f887a088a303fc228847707ea0fc4445872d08aa189c1f0866109d603cc3e782a70b1e021c04684f9109d1cb61f883eb115d05d60ba904689d70fc4433445181fe11441f888be866b)) (q (ReplayFast.packedGroup 6 0xfc42b88c3d0cc61ec2063cbe70cc615c42d140639426198c8128a10803f018c22b80c7003e1f448ce8c2b07e211ec39c869b0fa62e7c2bd896b03333e4c03d856f05d1007e03180c7003e197415183631f26405c2db85cb0b8a14c40cc83e10fc2471417b83348333035421984570a1211ec043808d0e721c340f3819900f60b042f8805e833330ec3e3863f0332309200fc2a308ae30d4219801f1f26405c61f85b70a620fc4284847b010e023439c8be90e1a079c2fa863f205e30a200fc46512ee3b5422b85090726021c0468bab17d20a242e6911b037a08c42fa84150836087430d91a922623d5c00f83de84cb119417b909f0eb602141ef423f9fbe2c0a063c06305461da48ce80c717ba0b7c61540c785461b34813824f0ed2031c20a863b0377172c25140c78fae115c284847b011a1ce434d80790fed018e0048a090866031c81a8a150cba284450583f108f61ce434d81e7037608fc0318a070152156403d40c78012282421984670ed227dc2f684a1204e093c50583f11f6e3e4c80b871d216202a42db85ff13ce13a403b82290a56076406383fb0c2a0994503436380123eda15fcfdf226a1fa211fca0b05ae06ec4f3806300ee3e4c2db83b2837742dc858918e83330bdc7e2837882ff14c4883417388e2043e2b8848708ce175c0878f2282af3dd45ee410f8bf6093c11f810280c723f473589e6801300246d483a300c62d343308667191e10cc0bf8b2d09521fd2031c00907461fb400483a30f7645fc6d4817f021e196403180f112ed018e5f4829d160614ec13e81530c4a03247ef805b0d321a7c34d85c302ae065436287110e7207240dd817306ca0d8c204806308f5043e0bf8009074603c4087417f80120e8c0d687b4821f30cc6298975187a2c0422a8090806b438401a810e801300241d1817f0cc219a45b68b870016136c5ba83f116ea03c44a487d300b601cc03f86a11cbe0fec5b2417f874600243348661052e03c46d482bf09aa1e643e9807f02fe13f40cc87d51c9d13f613882dd0fdd135614b89a918322cac3c48c8c857f03c4146800b1352327c646879907e243d403987f10d3a101c38d83ab075a0b5c2db85e718e5066627e807712b100260048b5107462d7422a865d16b2002c5a98ad7012203c449f409188661f9a004c00901e236a41d184d50fa6467403f8199012230d45cf8c2b08aa0afa0ccc92b12ee256c4a6896d02a6189c22a82a504ea06e403b83f11a0a416423d409181921fe434c869b0e7206643138455054a11ec1f88af917be02445d04199960630fc0ab805b081606622dcc627054a054c2f144d58fa210cc3f287e31fbe10a434d8c510e7211543f0847a82af03245f48b0317560a74048c15304f63782004c0f11b520e8c00587d1233a1f943fd80c9053a1f843fe87db04520e4c2bd81b900e209dc8aa84070816115434c869d032a30fc38d815502ae1ad43e683ab012202242dc82d7001230a426a83da8ffb3574870911b08e60bf439a47db8fb62eaa3fdcbe50cba2fa23fccfdf1cd62b7a3fbd1b912b512a6787872f045612a23fac0f113551fce1f88ca089532f642548c1a8e53122c3948b188fe310cc0d683b68fdf39ac0d443b793520edc64f472988f61ca487a47ed96b619645ae47e9965e42dc56b47e780b606623f2c9730cba25da3f1caff0cba2c0a3f0c3f10f621f7632e8c3e8fb719745d347d980e62e823ebc3e10b0247123eac1b104751f4e6ae90e12236152416087188bc709ec06481b90bc51f46618865d18691f3e595853516591e4e8d48693a1c2173c01544af9f5612ba174c5c50b960ba2300c7531d8e1d4c8c8452b8d261a540f3873b1e9a11ea1edc2f71f8a0bdc232909f0b5e1d6c29543d580fe02ba069c0d307bd0d3620a863a83b30f6c1ea8fbf01a507560ea81d8825b18ac096409b886e066202bcfc101361e4c1a6805686f311942d7837f06fa1d6c1ef83790c0214aa26cc47109b231c432c8c7280771054209803a85d70bac7818c9c805b00b433191d68f970fc462f43378bea0f22132c2651d810bae331865d1941051e19e8337028e0baa2c2ce5f1c0202b4747452b8a5616123e4c0870b1d1f1620a83c91cea0f523e0c27904ee25d20e8c1b900e207423decbab0cb22ea23ddcc330cb230d218ec329063a37c23dcc3f50a110b7e1f882de80f3409c12c84a10bda01e23dac7b50cd219843338cb48f6f15f42fd47b58f6a196432e8c4e8f6b31443318c5280f3410403c80fe8f6725cc61d8efd189d1ec61f88c3a85b7173416d91311ef51ebe7df8f7a823f047c25647ad88e6357201ac2e3099a00d227ec3a3132d06a68788bc6833b282c4f3913511f904d621b843112d9028660f8969226a2e72005c19d08ca0c1c820832d082a171400582c10be2143417e84fd07be01240d480a10269182632c8c3c81a30344888437988ce0de22cec6671915155622785f1094d12a6118859c879310547fc439b8aaa151c015437386de34441b941ed83ea18240f64109a06604641e48eda813f0a6c15291c280af027c08484a900ad034e20a839b01a51ea6288851700551e9e17e85f107b51e961fa83f118c505fe115822d173505760ae817e8f470e642da479988621e623d0c5f10f3b15bc02f410f821e002c28a91ae8f3310cc63e4765942a196450943d18ae6) (ReplayFast.packedGroup 6 0x2cac0a9853b04fa175c350cfdf00b6440a2f4ccb5165a10a407d89aa85530fc41d0417f82fe0a9422a865d0cb2002433c8c8b18f60fc40d58b0f02a60aa45fd85e918f643041d086a717761a6c858848113110aa631382a901ee17d41198a2b01f6032c4c4827b0d421202345c95107422572342c69b090105fe00481af02fd15661c387b882ff19e4321838500121a1433c865d01ee03ec0bf43df87be1eb20bfc5590d1605fc1c38aa482ff115423d87370e723c5434d870d03ce05fc86089be82ff1f1c6028bf11cd601cc16b8b97075605fc6ae468b8ab20a9422a8627055217d411981ab0d160e1c583897f143e054c0648fdf04f61a8634c81951e2a06dc36f468b88f61ce434d800b0a12021c05783cd00fd1a1633c8643005919e60d980088c7f0a9431391748c1316dc8e645fb9cd62b822f4c0f71455179e07b8a2e8bc703ec4c645d781f626a22e1c7111c6516e607d89488b3b3f7c485458981f624322c0c4f5027115be49e8fdf15a915b62e682370c3915ae2e2802a87eb0fd41f88b5e8ab30fd43e543df85fa17c41ef452b8f8e3f7c57844fd92ce3f7c57944f1870e0e2c63944af87e2327a1c9c9d51fbe2432005c9d11fbe2422004c3930016002433486610cce322c8128c8e857f19a42ce419984561ad2004c0090332002c1c98009204a0afc3e9905f0cc22efc397898c87270d3c1c94499893212ba0e8c27703a1136e1fd8580883f0a8420f44d58f6a3db2254c26d0f811296113875e89470fac7f9441f812a1b4a1c8c07b094901e622d839080130e4c005800908f219843348c8d00f21da40dd83a3161e2fec7c98a2b04de08ac046898908371ad463d43db98b60e346464393886600241c5838700160ed4238847508f21984333839307b640945b28c750fa6318c5da822d00ee106c51185c107de021c76781030f3a01ea20dd025176a08b414b80f109fa260a1edcb6318e631c414b80790ed206ec5838bf11f2608ac787897e87270bdc1fd90b504ca0e161fd909f07b613c42a54335852e0a6c14c89e286570a5c14c89de85f70a5434242bf852e0a6c5b6400b8012002c15f82fb183a0e3461890250f750bee00482bf00160e1c1c58c27184a409432c8c28857f0fec1db800b0f6a09961fd85ed0a9505d6153817480c701c48e5400b80c606640058fb682eb0bdc2328f150efa03a4043909f0eb6159486783de82e7021c2d78264803f19e4383400b80c6007c0b98b51186a0a94313800b15ee054c0058af7185603c46d487d312d62f745cf80c9090209ec8ab417380c6007c0048387001603c46d487d302e62d3c60f8c2917b625a457a85b9173905ce17b83fb21690136144804d0c75018e00f87d1003e00240318471070e0e2c612810301db0fec05490aa8077357488d803b1f6245f2063c38b01e225ca031c7d108d20e1c1c58c2505ee0f6c84f837d09e20fec20f401f874605cc0049027049e018c6188387003e3092031d027049e0e341c58c1d003f06ec2f34009803e018c33086670cd200245c490251709002603186690cc2007c00480c713c62db45c3845708662dd41f8847b0e721a6c38681e721ea25247c9901700f602a42db85310a1a18fc5b283fb0709031e0318669003e00243b4902705262d9c0768457018e144c228807b02ea0fc45a18941069a2cca0bac4570a1211ec0468739127a1a2c5a140c796e60fc406340eda04a277a031c01f00122d444eb806316b619643318b5d204a2d62031c4570866018c5ae865d054e2d645a983f10a1211ec043808d0e722cf434d870d03ce0afc49f8f93202e01ec2db85310c7e2d3c1fd82fb0e05018e3b48b3d053e023428483f116a5007e004801f0cc2199c03180ed191e292c3f986670cc2115c21987b508e20a5c284847b011a1ce439e8c1b0e1a079c3848ca1010e17d48178c7508ca0b5c19585b702ea15ac2b7833517b201dc1d58f63072a08d42b640ed80c60a5c334866701da40943b48c8b182e10cc046850906f30fc464e40eda04a291a031c6690cc2018c076837907260f843d283b78a36453a1c9c06301da0de43cc82970a12021c7db87a100f50de6646843308ae0a5c64f83b707e2113c23d911b0e862f5c1b1c681021d03b65178a49086628dc1f8836308f61024203837901da24347c98589202d0de616a82d70e9a288a1b1c2970e721d0c34d868121ea243485889f5021f08b413682bc80c7018c812810e869b43bc7ba410fa04e093c2f68769052e043c06383e107ea0fc462f81bb069a3ee2087c433086231ea063c4570a1211ec04687390f8e1a2c602406388e2043c3b48297140628cc11580c70dd601e403189d0818f1a6c36790f512123e4c85885b7031627c2031c26f0579007e004801f22fe018c81a87bb0eca031c1f8835f8c1230fa063c2a30a1211ec04687390e7a1c340f387730e12031a1a5cbe90cb22f9a063c7b508ca021c23880c70cb22f9c61e85f5205e309c16b832b0b6e05d42b5856f066a1ef403b83ab072a15b411a82168657021c1d483af072a02b41ef82ed0655031e3da8c5317d230fc2fa902f18520b5c0638175066a1ef42dd8077075d0cd62fa90e104620b0428a861a82eb17d48238fd700be05d41a0834b0ada0d7c30b85e8818f16dc7cd81ad1605018e00f917f0012018c813829309421da4063808d0a12))))) (q (q (q (ReplayFast.packedGroup 6 0x96c4fb437f8ae20dfa207ca0d1746115c8448be1214a07fa1a8c04508e243ec0814131812a023c4fb40dd837a0ac42f78489046233341ff809080eb02542ed8f20808b037407880dd035a002407d8045216216a4204808f01960fac2f191b7086604c41a88c5317d2189413e829f20ca14242ac86a70d521ab40f386950cf606945ae8153049a0d7c1cb859502761b8c2ee81fd0806031403a8f8886a319641538be70bb616541af4131a16216a4204808f01960fac14391b7086608c41af839706a2314c3128131070e30a428d840f0b6e3e6c3b88f070eed103e118861b0baa14046cf4131811e0fac8db843308f6142439b873905260a8c391877316ba3c847cd85d50b6e1a3c7ae8f1102623eb21a8c397011e032c1f584330c4e196415382d10a1215642ca86a7184e17540f386e30a36186c1a886be808b002406e80fb0e3a10cc207844f051e01ec7c981a50b6e011438186e5175630fc5ae80770e530a8c2c94703836226d2372c433011e0a9c16885590d4e079c0d886e505f22e72372d1631521103e00481ad01ba03ec38e85e30f7a103c629853b0e05103e32c81b1153104e60a9840e81bb06b400486e501ee40e406e87290e7a446c09181388e9b1c6c16641398e9a25dc4b6895b0bb60254790867b0f0604e23a6c74d047e2fa461f8699012a1c8c384813a8e9b0fac21986270e9a1e04392873908f61d7c7ef86990d3a1c6c1668bdf027304e488e475f95d62be42ed80951af91d3634d85f11fbe2be239ec729001206b437280f720721cf40d889148e7b0fac21987f90d361ce423d869d0e361a640d88a91059a189c54d472980121b9407b871d83622a4a06ed0390866178c20385a900b609ec1f580dd0d321a7434d871b0e7211ec3948c530c4a1c72394c5e307d610cc02d827b01ba1a6c39c847b0d3a1c6c34c86270e3b0d7c166c0c905991b960d98fb682470a242e68d5d046206f42a4853f0246043437246918d22154a2cec59d13a51c2617687348e0f16ec8b147039f0e0d7a2d4c3c51889140615181a516b913de147844f0ae2140479b8d370b52018427b837e8dbf0aec7db46d382c6003433846cda39e3272345c2850c5617346ae90410a8a15e2342c0870ce119e64a386631289090e064839721e20364039824289e32cec2bd894886ab0d542784261a0ce08c42948f5304c107c62e681f084870eac121905a8c1316dc87644a380ee128a2fdc35b1b7917c60f3869b07d610cc1cb807301b240f41aa83aa8bcf0fac8a243d5981e198c60641398aca1c62048c621043a086c28e850d0271002604880090ece0f543308669034a32322e1c22d14e113f611684fc87ab00243b3809107aa06943e844fd84562e3a245c26f04e224ba22ac98507e21a2a0ccce6b09022eda063c5fb125d024604883d509fa00241c5876708e2122c1e98479070e0acc0788da921fe021c0cd85b9033219840638be5184a30ec13d86b50b5e08a488d8ba687a70e8c26a409187aa13f42458009056610cc6d490ff01e2021c7a0819b0b720f4c0cc86690a7208fc4bb8c3f0d3e016c2e180908333066462843d38cc2115432e8973012230ea1e5c3d3079618622f1c5e31606199c59645e38cc2196458045538452154a2ebc539189d066664f84af1352306413781988b7316e45818669165516e6330865d15fd15be20386671355122e004876709160f5427e856e8b1317d42108ad08adf11c426a90171f2617142e580090336020c2ae84b90a4a411a2b6c19f153513f60d2800889e34024182448b87aa3eda213c4270cc219a452444279422197450a44098eca19843338a4a880f25d432c8976847f08fc4bb43df9fbe2c0c87a8b1887b72c0c394893a87ab068c00443ad935619744d3417380e605ca154c45705510d9639b87391e2a1a6c7ba852a807739ac7ef8ae880130024198803a82eb10cc22b847b0e6e1ce478a869b1eea15ba01dc03b001205d45b6865d03662daa0bac03b00120d9433c8175170e0e2c5ba85b901370fc4219809b00b606ac56e41758cba03ec0ba80f713bd05d64a28b7308aa06ac56c809109020e1c34c817516c50d9601d8679046708cc5c48663170d08ce32c865d170900ee01d800901f6417a04dc0730136036420484070d3e1a74388871b04650d3629c8e2c84670d9430483ac82ff14ec65a403b80120cc401d817f001219e42f38c7d069a08cc2f1434d870a0f6a119c45707e211ec0d587390d0a2c420b9c08d0b4d00ee00483310cf205fc004803b02e603dc2c4417381ee29240d5842913a900ee00485d70cf205fc1518233216200ec0b991970a12021c046858f09f905ce0b990e107c212bc2b684290be21eb4245403b89e20fec17b803a82e70a8c1418509010e02342c7911b0826105487082a307be05ca119c6790bae05fc004834d084e0a8c119850901f6465a119c087011a13f411980fb07a9109e1c584f101da26a21a6c0d500fe0a8c1a685f5046606ac21380af010e142425784290915109e27883fb0a950d3622b842707e230241a68bc6884f115c213838b17ae306403883ee884f115c2848427011a2e6a304c5310c1113f607d896682e7035422b8af309fa302434c80911e2a0e1c074817317e917a61ac847a8baf05fc00485d70cf20cc46468663191d175e00483310cf205fc0d585e90cc6) (q (ReplayFast.packedGroup 6 0x1aa433d838b9a6e17541e182ed06fd0dd651e8b1f1e8242545bd8c0f0456338c1a9cf1706a1039e219847101ea039c22983eb00f211ec4e987370e861c8c34081f706a227842b98ccd0ac6175450280951e4228d21a8c26f052e0af20fbc22d045627cc06e8a0481cf069451e8b7b0ae234dc235909506fe07dc6078753045602340738e77030a3a5219dc01f08e2099e0d88f628487351c36f4065845a0cea01fc22b06e9007e00f80f10015007e00f800b007e00241a883530cba0e2c21980651ade1754121896f2192114c1f5895b08f6025439b87231e4225b2121c38b0866099c22983eb08f61cdc39c869b03ce3f7c1218af880cb10cc032903923a608fa1a9c351003e002c01f800912e6310c57f84531fbe1a6439183531ade19c42ea80871e4230ea1a8c393003e002c01f8009093a0e2c32e843306a225dc4b790c91ade114c1f5895b12da175483c435188ee10cc0329039021611ec39b873906a230fa24ec393003e002c01f800912e6310c1a98477856e0b121a9c3eb08a603242198c510c4e30ec1cb80730be21ce423d80d9808a03641ac83530ea10f564b9866312e90e4e005801f007e11c426a8d6f0baa00240f883eb08a6432421983930716198c23d8be70e6e02543918f2118790e4e005801f007e11c426a8d6f0baa00240f890c917ca02543d98c3b0d321c8c6be41078e463c82022c6990e9a1a7200fc0f7001700fc022800b003e041c7c985b7086600241c98a11141a0e2c22983eb08f642c439c89e705fe282a1c9c03f008a002c00f8107202e3e4c263828f089e0334315843300120e4c2ae85290a4e14941ea838b08ee0fac0478509052609a4182856303c111de8588563174630dc1548be087ab18ac62183eb011e11ac849864d085a0a4c2ea83951b3d0e4e022800b0f16007e0058045007e10cc00480fb03e207fc1f5808f003e0e2c331850905460d0e7a08b5a803f00fc022800b01f607fc065800903e2023c1f584530866313c43a862507262bfc13e909517ca419414f86a70d52156434a867b1e822d6461d8153072e3c8409d866d0d4a17740fe8343003d0e4e01f800b01f60b362388175834e14f2005c045007e11c400581750205099e57d84290f1d05d6219800904ce05d4166838b0726241422983eb080611ec48188fb0e6e1cec1cb80950e461a541e085530baa23e4261841322350e4e1c584330726114c1f5847b0e6e1ce434d81e71fbe090c4e54393939a10a47a089da859b06bc4df417584ce10cc1ea83eb011e0b341c585090546100c7a08174859b0f5422b826708060e4c353869b0a560a7c166899308d611da166c2cd1fbe446c58b841308ef11dc2ca43d58012099c1ea81a3035e294c48d842914c5100e14186e72166158c20985cb0eba40721eac45713362c747ef86991e2a3dd41b2d09518190b3604783eb055610cc735846b1e8218f459b8bc50baa0a8c87b426785560b120ffca110cc6284a005c03f008a002c7db41f1893a3112005c1ab001207c41f58453086607fc00586990d3a1a6c38d873908f60e2c4848a470c4a0b34519400b8016198c2ce41ff83e2114c1b2838b03fe068c0d7820107261a9c34d891f1fbe295a100c5630402160413341ff8716023c229843308d6425426183930baa1a9c354869b0cf60f546be81ff17890d9604783eb08a610cc23d85090e720a8c34d83650cc6100c7ef81a315b5100e7a0867886cb0fac219845308f642541b243d58f8e39ac5cb43939eea362c15185d083e3026c0d581f108660e4c331899d163e016c8de43939952266c7b88b1c83e31a6478a806fa12a01ba04dca3b0cc628f2037c4571eea0f52022c03f00120114037844f1f2616dc04d839301f6314488d838b03e10e4e004803f008a01bc04d8f930b6e113c219865d01f6109c168911b0d4e30ec5d382ff83ce458a124c0770b2507c661f84a31755026e07d810a80df002401f804500ca46dc219806f0a02026c1c581f1149226a45958fdf0d321a7478a871b1b1609241668c9e83e30e2c219862703e2242400586990d3a1d3451941f18196023c16886a70d5219ec0f38627071610cc17f8993072e35f437185db08061f1c036807703e2255a17fc69b1fbe17c458b409b88660bfc23d87370e723c5434d823f0726362c15181a31292026c5ba42ff88660bfc04782a70a11140608582f3835e14b2037c03f00de06ac213406f801200fc03282f3071601bc0d58c5112e60b4461d85f10d4d1226038910c80cb0fac1f8806485e746dc219806f05e60bfc4868a3708f61cdc39c83518d36079c12142ff886619744848a330be23fea179c433011e11ec2848739047a0a9c34d81ab187e43c44bb406f8356042a022c47109aa03ec0048045236e0bcc378808f07d611c426a81a305fe0e2c165835116562e1c0378cb4881f14ec13e86a086a3196416885bf16510bfe219847b0a121ce415182a70d3619e47ef8adc85e711c40d584d4859726a432c89a6808b0b2c17f403f808a351c01f406f84fe14ec0a986a0807f00240228351081e12241f5845301f611c406e8131210e34dc1bf82930baa0bb41e1872b0d5e362c381401f81860314010806f007e007c179448981f61c72207c009008a0d4407d840f211203ec09883eb08a6421c69b82930baa0dfc17683c30e561abc36e8d8b13ce) (ReplayFast.packedGroup 6 0xdd60dc871486cb105c80840e1852e089c0dc80e106a105ae220805b02d63c3a19dc43905ae14c43b783b2865b18ec79b84c70aba14943cb431f87ee42aa17fcee31dfe0c7c70142bf898a07d2120c3f90bda18ca0abc0c70076007c07d82be818f00ec01084f70042351c00f80c705fe00241208453065a055c354867b03ee0fac1c580208077008400f800900760dd41bf83eb070e425415f833b056e35bc2ea83650cd209c45fd80950456106a1b2c43707d62f7404a8365173e1a2c6158af71afa44b424042bf857e30cc3318c30870f25ac334898886ff30b43348c7e86eb0cec6a3802086cb39ac34e8695060e01945ee433b80763eda0abd1b302ad0cb65168667141109066408667185900ee1968021003e002407b905f21f60cec1b2845307d607dc0d78375007609021bac2ab035e446c209863d0baa2a044dc8aab053e43da01dc1f715020c1c4f490650d4e1a6c0d5803a86cb06bc556433b8356100a196c01f036606bc558866315650c1e114824885ff42540104249891239aa120c455120107de04a808f13f506660cc895100ee26120ccc07100e62eda063d0fb0043007c01080c7191a06643348c34838309dc11486b4833303ec00f80c718fa002464180f7131a28bc0d58b11034612045b68699054645b2063c021003e031c33087d0818f03dc06341078b9a09846ae40c781f6008400f80c70cba06ac515898918f62c3c079c2d101cf401424040c7803e002432e8c7e8043031c3cc8020818f008433081b323390086063801f01ce0084227830716220a3c31d85b70012320c0cc80f3223630d45df8c7d045a458c3908681020d066601080e7089e0a3c31d85b70012007c0638c83145e06cc61a91b322361a9c5df82ff18f9039e00f80c7191e199c61a80fb0041031e01080e721620084078802101ce113c147863b0b6e198400f80c703662e7c5048c2b054e0922063c6610042007c00480c681cf198407340c781f630b2010c01f0042031c21b86611319031e010801f001219843338c83131a323c1f58271018e2efc85b812318fa00fc5ff40c7845a15ec34e869b0e361bac0638b11020f0d445b681a11569031e19685b722c631f203cc1070d310086010801f01ee06c45474021a0be007c063807900420fac00f808f01ce42dc09181b318562f741cb8c35053e176c6cf40e7803e06cc3dd4079803e01e4063c1b3141101e600f8079036625aa03cc01f004201e40d98c3480f30a9c8e481b3173d00ee0cc80c68043002400f81b31859007e0e080f10382002400f803b01ce142c00f803b0012039c0e086670cd207dc1f58433148e0a648d98079011e1aa41c386950cf64254337822b002603140108c9d0b2a04ec2ee8f8883ef32a451d90b11792324415483648383002400f803b01ce19a40e082b71ade17540fb84530482432419d868b22360dfc295837504560a5404a8993126e3c84137835686ff0fac22986990e461a1438483c286eb43d47ef8b16867743241f586690cce269c60b82710456025417cc6b5193909062298d6f0baa432412089570f8e025437986db0e4e3c844c94241a1920fac6b785d5086609c434282fb048608ac277824084871cbc5cb42418d6a2f120fbc009003e00ec07381c11ade175415b86690cce32a44cd90c9181a0bec11581f70d163c3c58e41f7933610cc5e4868509dd070636f801e81cf19a433082bb08e2042c26a83eb01ce113c88d8bd7193e08b403b801301e2109a073c3eb08a60aec23884d50cd219844d480e7084e07045eb911b1aba327c1cb90f50d321c6439a872305da18d424c41c18576198433480e7084e0fac2bd869d0d2a019404380951f820abc60c40e7a3661a9c34d90f5193d00ee073803b09ee00ec121801e80770be407882f901ce007c33084330012090422983eb03ee06b40d2803b223617346ae81230a922d3419d893b12ce09bc11581c106af1d5415e433b85760f7c34c87230383105438c873505820bb40e085d507860ef404a8397181100ee23b803b127625244ac83510dd61b0c0f38997072e01dc1d5835706b240aa01dc03b0d3a1a6c34a86eb067601940438fc105261cba19dcae906a22cea0fbc009003e039c12083eb08a61984219847b0e721d0c34d868103ee069415d84330676048c1ef83db12ce03d44a4433b886600ec4ac84f106ea24ea0fbc009003e039c120845303ed0906330899f034a2df412081ad16421fac2988f0f1aba11da17cc0e7003e19842198009236e0cec22790171f260c1c29885b700f642c4054837f07d60e4c1c3847708f20be451144798f36004a23bc22d08eb06c453e439387d611ec03c873913ea0bfc51b437fa16246dc2198b21179a325411683f100ee06945be83510dd61bbc0f38fe90e3e17a41d7433b8012039c00f8661086606b419d837f236624344ea8393034a278a1c9c2970fd614c43978d5d13e90dfe15d84330d4e1a6c1bf83df034a25221bfcf150dd21a9c34d82bb06fe048c1ef896701ea24ea1bfcf150dd21a9c34d803b127625641bac22d06a10cee0d88ac683ef19a433087f081cf0cec6a380e681eb08ac1a840e78676007c333800908e2039c23a847901ea0dd41c989d303ee34dc7a0909506fe17544f08a0505da0d4404a875507850e4e004801f0cce0cec07380f506ea11e423a91b3011e))) (q (q (ReplayFast.packedGroup 6 0x1a9c361808f04ea189c22e82a7019630e424680770b4e2a540cf8b5702a6457c0e58f3b202d00a607a8029039b2bf40d78a54805300a4264802901f63d04088c1af14ca24742148aae805300a407a811116ae07340c58c2e839b03d485883da822300a421580f5185e10a4858897080530444161802882230b0c07a8111089618a44b880cd051e41bc0c6c46b068a0dbc36c842c822303d408882c315f9044608880f5058630bc2148b5702d7067c54a411181ea142c088415f84522f8a088c2c312e103d607a8111190a2c8c0c6815f1482112c0b58c11045603c40f689a082bf04440c68c1102be03d4642844b1962117414d8f7522363c540fd8bce831b04440c680f5190a112c04e81111482044407a8c850896446c088815f19620a6c591826f179e08b415e811102be32c40c686e91e2a44bc1688087039a328a0f6c29504de0af406b86ea831b044407a8c85089607b40af8cb10c4e063452080f113420324173845483db044407a8c85089606345208169022206348648a40831b044407a8c8502be32c45bf8297089606343748f1505a205b4651418d821e05ae88d8bce82bf044407a842b1909044608881ed022203d412d8b0c8223044485c80f50c520b6c067815f031a092c89f844b02d63ce42a882fb0c52112c15981da85f711a4130c345212e10b41cc836a82d7112c8a3914102d61bac34d90f5180608ac06b8bc284970b6c0c6815f022203d4894824a81af032406b424ba172261c5fc8295045609820c6c15f05b6044485c80f5031a44fc225824b05cf3ce423682e6849741dc125844b02d10b9e37d84990abd092e4c380c904950b8622582b70c52076a0c6c18d04b7112c0af82db0c5204b415b81da831b057c08880f5130e2fe45b4822b04b60d420afc2db01ea0b9c225818d013b36a423685ad068a0e0404e855f0ed6057c7a182e10969063616d80f505ce112c0c6816988da0d140b48380831b432416d40998c52112c0678349037a0a241578fc11b5202640c68f431f2e138c0da42e7a19244fa06bc0710372035a125c987177213f45fc8071021e06e412542db82220eea130c2bd04b71bac34d90f518f1092e06b86ea84130a6c5c141dd885a0f3c2af41db88da033c1a28fc1085a127c3ad416d88ca425c0b4c55f0932121206bc6cf0d36036c06b81db03ba10140b4816702d904b6233844b068a1bec2838daf095a12ac1cc82e70259062e23591268223142c08880f108f6113c147906f020e03c4899844f02d61ba478a8d8b08e505ae087865f22362f4a088c50b01ea44fa083c3450d660dca07ac1111646062c4d0816b01ea32c414d81070f123042083c1111646062c4d0834f02d603d4658829b0c521d245e78289020d03d67ef869b0dd61a7c36286990daa016c13790c901ea35bc60882fb1946175411580950412096c5e78ac90b9a08e4125416b964626847ef869b0dd61a6478a8a410532362c65180f5196205ac860912f1822021c0e6c5f508422b2207ac7690ece304407a8b7e831704440c580f11481062e2278111053207346588261182243043538f9322361b3c2db8bcf0316325a130c34f02220a64147844f019a2c8c13790171f26446c04185b7179e325c1c8807704c22dfc1569003036e11da130c111089e446c5e7834f192e01dc7c985b7053210e42c98ca3045a405c2e28083097214c448381cd1962117431380cb019a2c8c31483510dd6079c7f4846521b210b4635839507e60d5437141cd869e42c480b8f93179e325c04185ff0b6e10e403b85931945044608881cd03da24d485c83bb21920e8c5778b1b0456025458a820787ce1ad20e6c111039a07b632f8b26839b0d3c85880f11f26241c57189cf162a16dc2508077053210e42c98b1a822307b408881cd0cbe451c4d28789182907be21c841b07e607bc206835483df0e242f0416f8dd2102c103411182220abc0e681ed069e18a40b78289037a173411882610c820b6c20980ee82df14e4137865f134a2f4c22086a1048e1cba088c1cd03da0ef414481bd0b9a08c40f7811102de45021ded1330cbe26943a48bd2839b03c41de81ed2266113c066834f0c52405c7c989072236020c2e284b9039911ee32f8a4488ef08b4792810e839b073408786eb03ce11ec03b847688f7197c64d44778872119486c842d0dea11e21dec1ed2266113c32f911b148a2f4c23b8ca683db4254285847b07460adc6b787610baa14e413786290912357414485cd0a4a15e426581ed0d42091c787822b1e820ef20f6c5d5133225844c88095052a08ac1f382bd0dd21bb436a86950412030c0db806d03d9122629c826f0912110435082471e1e1cbc3b1448992aa266437b896088f70aec285810288f3197c637435396462dfc1a980cb0f8e44ac22a44778d56362a239cca70cbe328a12ac71b075d092e0db824b0512095431c445596fe2c8c5e780e1182110ce89a8c3882d70a6c313865f164626845bf81530fd605ac2988d5d179d106e1c4909c880709fc2dd91350eb210fa1efc271044e0af4375869b226a32621edc97115fa10a4838415b82b619d21decaef08522d1a1d9c11b09590b16820828d0bd60b1407f825907663dac2b58638876710542a284730c6e1e542da4393948a305459391191fbd0e2e1769030870f3dac0a04005800a058a10ac5bb0429) (ReplayFast.packedGroup 6 0xfbc2aa846507c2129c17e81d8805300640028029035a2e541159077179e017c4aa8271057a1bac34d917680bf001432f878b17a500a600281ad000a0b14014801920ee017c06b865f190a1d244d0405f9fc200a6002830500323e4c0f0844f01e2033407f82b90e660544002844f01fe017c0658f930b6e09b483b80290c4e197c22e874b182100a6002844f01fe017c182806d1912326c01484390b2611ca02fc05f01ad00a6002844f01fe00a46584019800a06b400c401d84aa1a7200cc0df003202a46248b57174a30bc507800501e225c4038844122e21a7438d86950d321c8c3be82af0ace0a947e08da9010e310422c815b0c96006c2ec801d187212341cb83ab01820efc16b8f888153006406f805f0cbe2f3c520826d045a325c15789a11f8236a404382071945017e078865f1481006606f80e50032040c61782a70c860014227830500da405c7c984a7187215142db85f30872164c62080ed18460fcc16b83af0e2e3c54897808700be1e9c87486151ead006606f80e502060014182806d089e0a9c22e865f190a2f3c1168f93094e02a464b85b70be610e42c98ca30032021c2d383f301da31aa00cc2fd205e1e9c63586150c22006206fc0df01c631348648a0e81c7001414680d721921da48598a31145227bc4ee8a390b6e10e414b916306c61c8206bcc8917a62e0c522829701e2035a06fc0df212a313206fc299212a32245e98cb104da08b415e86e91e2a362c239802901af1d244d2402985322f4c136822d057a1bac0f3870d19120c1403680a9193600a423c83fb215500a60f783f30675001601480050512428401481b301ae00140148afd0b9a357409190b108a214fc2a48aef126a2c9c58a90f50d321c8c03a8b1b21c20ec4030850d0c3608e452a40d7805206cc01480052162048c06b8c2f17f231e44c390f504561a6c375835116d2068455740d781ae00a40028d5d0a6203d406f8c390fd62dc40d08ab881bf016c13d80e30542001488d842f00e6037c34c872300ea00a40028d5d0a9214fc2e6810721c20ec4030850d0c36089411c8f0f1529041e01480051aba14c462087eb16ee0684560407588b201d207ac0e3000a42c44b88029000a42c44c880d71aba152429f85cd01ea266487083b100c2143430d8239123903d6115826f054211642ed809506ae3c82071c029000a446c20b84131aba14c4858812317c625843f59011168d035e0148005223610bc6ae853108a242c409185cd1912326c60a89a500b609ec03980df0d3e1b1407180f7189a40ac1158b83159a0acc11c851d01ae188c1f086b481c7114485889a502460e4c3e98ca681af021c04a90ff194d0266225854d073e1714850824f2276121c0a090f9005502160a9808184f61a82002c0290366001203dd005225d005679681d0800b00545718005126a2bf403d8aef052a2c5421e872e802b001403d8015174a2e544aa8295045609bc5e182dd09010056014801503622a5200ac02900f60014116801503da00a400280808107107c04a83e70d2102060d8891c802b08b44b08c03226a1a6c3758351034a2d1a002c029034a03c401490170a7e3e4c147844f019a01ec31482530572038c0f0801504d20014040407b805206cc01481a500f6020c54a407b8106295404c807b0106021406b8b3512aa0d44375869b22f1035e01480ab01ae043c1a8820881af00a437581e701ae112c2a6839f229a16dc1b88da905aa2ae424b83ae81af1bac34d80d68133040c03dc08301e201ec042c22d14ed01ee01480ab22663e4c2db901700f60ccc147844f0b3e0214200809915c6273c58a8b0d00ee10e42c982e91635026613782bd0dd6079c05490ad060a01b45578ab915460fcc3274085805202ac899807b0be6143419980a90c420f8452a826f057a1bb434a830500da030c043821f20160ce400c8aa2810706c4014c029159200a407a81af189100a607a8029010603dc57e4083805203dc01486290382041c041844b0221020e07a8099189a041c5f180290382020c0788971051230bc29c8fdf00b61a6434f87230e2216b404381cb188230e420d8c2307f6427c17b854b0e6a02120e5c4590bb63c8461c41078052070407a808301e225c408386290512419c0a8827b0a721a820e0c0f50052020c04c80f112e22d5c2148c2f08960b9a04ccf4101ea00a4078897101062d5c2148c2f013204b4170409988de03c414486290132419a041c02901ee020a0b5c3f30381044615980cf08da16b41a281dd03b5020e07a816b0105041e617844b0139020e07a8ba504ea00a45ab8153010630bc07889710192041c5f181b9053a19fc0e885b70222313431381950d3210ca088c44b1ade44ec1cf85430281041e07a802916ae020c617844b219205a2041c42901e225c2014c02901ea0732014c0290346020c01490b12236112c08840d7955e3f7c48e4083858600a61eb80f50052313450782a7174a09d40418be304524304353810701ae25c2083d0c10d4e1b3c0dc82291f2616dc8b2408381ea00a46268a0f0396040c07a8c4d051e113c066862908ca405c7c984c701060984196408381ea3e4c2e28c3916ae054c2b38083031208d454a4083a02e14c47c9844f01ea1c2c38b8305020e30bc483808303de12e486c8c2283f7041c83741cb941e040c5d28c4105a2)) (q (ReplayFast.packedGroup 6 0x198c5d4411d823a044a09ec01f173d0476078813d0075044e07b800d007e1f6c07b800d007e00840e987bc81eb2f5c32c8bd4811319744ac40579876198c61e400d801a022200bc5cf09590036078803b08de1bec2be82b71f820d141be8507001a015c00b8de680af43843498056801b425415b8fc101e200ec23786fb0afa0d141be83a31bce03dc215804b0a0e351c31580cf0e62076c00680070da610547bd8503037e150411c851f215e053c256814103d216d203cc07921e103b63da844b0225037e1cb90c68113022407b80ec807f03d401f80df018e04f408e40e18cd21b0201fc0f5007e199c070801f177900fe08e82b7052e03d409f80f10cd216c4135809912ae10dc81390c917922f1412183eb007d04fe08e80f50cd2199c5ea813d88de444a093c33317b1047607a86690cc211d45eb40d78cd2035a089d11b0f69041e1f583f116dd03fe33086671711015e234855f05fa0e6c02b40f581ea03fc14485b101c103fe07f8d47020d015e8cf8056820f0aec16640ff9a8e0aec23880f1230e19a433383d30082305c65489a7045602541f582f881eb022415d80ed8f6a038e23881b1042d038601d8e170041037e3348b3681af199c5c240cd8cc2199c5ec40a98cce2f52044c2f50041017e2e6911b1f26112c01d404fa2461de2020d0c909a900c60dc829d22be0dda00cc4430e5d004602080110032069c54a40198062006400284d507a643246b78671038e11bc15b862b0ec203c400682911ec21efc178401980620014027801909aa18ac02f8102809f00c40088c49000a2bf426a8a0f174a0064027818b16ad013e0028c4b0a6e032c13c862502a60a8c84a8be3037206543b8804f1871017e066828b089a0632008c031000a41ac002803109aa02a4002803109aa006402f8a4301120a640028011194a409c1ef824f1346034e22681fa80bf001401884d5212a017c0d380310cca067c52080cb0c4a1152054c6711ade432404385d501521f0c60940a98cca1f0c6084089a12a304a02fc03101a5017614c81e4809f16ec40b403183622a5401881b1000a3d8a018c1b114ee351c84a81b1152a001456589bd019606945328625035a29540708a86803300c400c800505861352018c1b1036600640028216805f00a402e401b84a23a9a00cc0050032022402780a9035e069c0cf80510036001483f90c9005e37b4766802f1ab60f1c28f8ed1064a017a00dc019011202a40d78005034e01440cf804f0ce2006c09e8d6e8037001483f814f1bba00c401785f90bde084433a8425023a006a018cded1dae38847668eb91d8612c41ac80308153006407b808901a5013e00c804f0356069c864823a809f02a400c867101ee035c0cf8d6f000a0adc067862b038e084c1d1800d1ed6013a06bc019011219c415b80cf0c5600143b081b5031e03c411d82910b7902a600c80890ce20adc067862b000a0144247817d02ee06ac134820d047502266a38018809f058c13480f10521006600c804183660b0a014c029063a0bfa014c31706460c946fa4019808202a401480d7034e067c0a68519028a147c00c82b10bde454c2124019800a41fc017804f003202241c48ecc81af0014054853c8033321c5dc8a29185e2da400c8bf8809f31245bf8a41179e32bc6088019811a0062020c0a9009e0102069c0050a7901f6701918b062237e202ed1bf1c0101067a08040805f00bc0af8ba48083038c02080a9036a00a484a8301000a41fc06f84a1204e17b4233824f0526186c069814f024e40ec7df80af00ba01f411580d70b46304a069c75309ea3d2c001804901a6040a071c041015206d4002907f00524254002808901c6377409f8f2f07f628040538e791c3a3a14749876d1d39038e0a78753067a0fec50080a71ce23a347498e9d1bb616640114041815206d411a8225000a41fc01480410112037c813829300ba381478280e3062a0c8430a8ef71dca0f2c3398e93015a398a02ec08900fa035c5918c851e1e017206bc66523b501761a98a40808308d40a481430602099406b8a01014e179473c8e9d1c3a39c46ed8e9300ba139425985990081038e7028f0506523c0206fca01014e3a4c74e83271bb5035e0a18149046a001418080d71402029c7498e791d3a38747388ddb0966166426e8041804e010206bc5ed07f61b2430c84cd0ba502a605480290a2a0e1c69b40a9805241b2044ca1d0196017a03ecc2f18920e2461140298052001402890950475017e6368b0517622fbc5b08c230c4a0382028c1a70362123a014c029035a013e002817480530014247904d0362167c0d281210ac6128485f8137014e28047398e811c3239b45658a55152a26f45328a8702ce06140c340198c4a1292002c00519ee00a407b8005003242dc02782c5152a2b2432f8acc805300140d58028809f069c002400f845e06f412b91311ef601f410c83cd001e3f72014c1032162006600281ab00520062017c22b045a2e52014c19b0009006600281ad005200645f18c2f00be2d5c0548c4d174a08a40dc8c490ace3e84620862712e21104038827701920a74002915501b61a6434e81950da205540e884bb070a21b40b28c23187209dc11486e102d601440278089005e044a054c2c50009017e5f18ba50452001414680f1089e0c14507806d0f1631341ba845d1882) (ReplayFast.packedGroup 6 0x8b4093418d8862164a0c5c50b018d061e0638333004213dc063c0c701f60fac23884d50266003c22980f10226023c0c3818b0cd2015c0ba909505522f9a0c5cc9d17aa01dc627860317a9061e33184350cce2d645d38c3b00ee16ec39440ff8cc62f9a063c1850266003c06380fb035a03fc0938ae7045a01740788408827704ec6298b5b0c7e2f9a09dc6250cb22d748ba8be881ff0614099800f01f61ef409d919900ee03c4204815701fd06163ab80c682673d0409941759752198c5d341738fba30ea099c0fb02e606140998174830b008407d80ed0666061432c805f1755061602f8ba881db03b43ed4133839205cc01083eb01e203ec22983b5051e0ccc67b8f93202e0c1421385b90b6e172c2a1806d084609d436583ef1f5a1fec156810d0266087c1118225036e1a5c2f34173804203c407d805f024e08b40b98175834a1ed2093c6670cc2049c070417380420fac2298333060a109c03686fe813f027c5ae829d17d105b613b90da825f08d4097416b887a43b2014c3e10051059e21d870682af0a640ab400f8392003a005c1c90015007e1a7801e82cb104c3e241638a76175a0afc29713c1056e29b8c8e825f0ad42f7812e82af0a9c1518b5c82ab1f3c588415194660f8c51d4149847e30d209dc35f0cce04ea02fc05f03920694007405f80be072400781491e821ed20a4c0fb029105361a387a882930724007814903463eda0a4c1c9001e0524848802082930724007857501ee44a4076413f8ade1984203413b8cc2328208ec30f1df1044630881f281bb09ec21b80da813b0274088400f81ba002c01f800d00be047484a81b301f606bc37882a31b161a9c0f3813d086e0a041758609001d047606e800b007e00340d9811d00be08dc37882a301f604f404783eb086e362c354867b0d4e079c0ab83b508e20bac1cb8595027643b403985d505da16dc1d5861d0c360b541ff85111fd63ec41b8411da1f6017c0ab823707d6114c08e82a3011e362c354867b035605242ea83c305da049208ec05f02ae08dc07d81af035605242ea813f012a055c1f5845308d6157c17683c30e4a1a6c08e8663137d05260c984c3009e3c3209fca030cc6281208ec90b146a12044e940df8c5611ac1c140dd81be002c01f800d023a11c40818297027e198433380c707d61eac03680130456031c85d847101ba10c407f40dd99420374603413f8cce031c85d83eb08e2102451a80dd140a0254115813f07d2242a09fd0bb0f5606b403689d30186420c1a8411d88e2040c38182a3018e1eac03690bb023a06c4548411da33203fe6c586a90d2a1a9c0f385950baa0ed423885e7205a08942db861b0c3a146c1ff40df801600fc006813f01fe055c08982a31b161a9c34d80df0cd2199c08e89a721ea327208ec6670cd2044c15187b5212a047433740df8226362c353847107d6055c08181e70226032c229844d0516466403680df189e30ec1cb86a50756050e1a08f0a827f002c01f800d01fe3edc3da811305460a1c06a8157212a04fc3348667023a1f1a09fc157011e0fac1518d8b0d4e079c356844d01960354229906f00da169c06f8c4f0f8e30ec57f862504fa16540a981fd0499037e8cc8663187a037c7a14113822619a40ff40ff801a0f72005c0ff0366002a07fc00b01fe017c09f81af158504fe33181af158904f61d68663059503fe00580ff0366002401f8331027e0cc400482f505d60024151833105ea03ec22b813d0cc6196416584fb00e630643e491ca827b002407d82a306620bd44ca8457075a04f40a186a70d3612040d58b28828703a47ba80870b1e305a09ec2f50546197435984d9071a142409e80870b1e306a09fc2f5027e198c32c84ae827f1fcc32e837881ff002c00681b300120bd419886f0801704fc00f800d01fe04fc0a1800b0292199c640414988a21984641400b801630b20a1c009027f03fc09f82f50286199c33087571959050e17a8c450eae0f1209fc0ff204a42ec071413d88620b7a096c2312295041e87085ed0a2612842b486930056145430c40ff807e003408380ff1886199c02f8ca881ff002407682f50ed2409c149811301fe199c60b811d134e327422b8379045605ca08ec45706f208ac0468ce30b4e3c5403686e905160d4459440ff81da0bd40898457204e0a4c3b48c4f17ca30ec07f84fb12e5044e0ff8667148d041e3348107021607c485882f512de0dfc21482c515f5041e00486630cd203b417a8769204e12840ff8be7052630f48cc80ff12ea115c2f690e107e2023403982df0b4e0e341128c27095a0fec84740ff850e034a026c7b70099035e21b843113250266225812d02d900fe01f809901ae2ce433186590239035e06b803f0132471c59b865d08562cea06bc099057600fc006800b1661026601f8b2f0cd219843338b3716762ce404c80c6807f00fc0d980d70cc606bc53340d780be06bc534403f801a00fc01082f501fe1fb201fc03f08e2035c333810308a2278406b847101ba2d2c115808d08ae031c14381070b1a170206bc9d708e2037459e829f16a640945aa90a50b2900fe01f805f01ad00fe089803e824742dc091410787c2041c1fa85ed0a26128428d85690d26186206ec76901b9047659b90fb1675044e5ac82f51e8900fe00f8b50801b03dc089800d007e04745d3813d0856)))) (q (q (q (ReplayFast.packedGroup 6 0x16c7148dbd064e389204fc1a71531027625f8688813703e4509408987563abc1d4406f9426195c508405f988a195c621402b8c5a18bc01540418a3e145c28d83fd1fda1054037825f0556112421781d70a46144402081370136017c5458a7f0cca2a2202fc4db0a2e097c15582b70526146c28f80a700be2a4c0448d8a80bf145c12f82590456141c02f409b8a2e097c15582b707fa075c28d851f138226d404cc665137d0226353869b01122a6449090f315790226353869b011224547558a908113025411586651cfa0f9c55d406f84be09643068613059e16d4256405f8a2e144401581410b6a3adc2e3807f00be394c72582051c6d017e05880bb1ba1015e7938efc8083010415a812a80830cbc810402f80122a52014c02f0052010417f831b1dcd010619391a0807f00244de403b984e0f9461e4037a39e14dc29a8b0a805b199432d8a48804314dc29a8af6803f43c45c8401583aa00da007c401043d003614c815e8017089c13691248013002c0d7800b001a003c004801503460262006c015001a00b2007c00d0016003c17980158366002a006c015085606140058331001e017c00f800f00160cc40c280fb001a15ec34c8f1501ee01bc04d401f9792198c5e54015801603ec01d400d8e0a2672005c00d007e007c005805f01c1002e00a800b0042010414780d2808300fc006801f045a002c0108cf70b7219843348015015215ec34c869b1e2a1bac1a88b870082109c7898ce3010e162460c4041886e11a41598da901de306404384af060d008600f8020807f003401f801f013900fe00a800b0c5200340e4801f0042112c1a2846501a23d0c16a81731eb610c403b83f1060a1f942bd869d0e360ebc1d585b7072a3e4431d401f802a002c2158008802b003c006810b0016007c215837e80170034007847109aa00543b3803f001601043348174807f0034238800f002a0f4c08984d50ed203fc01f86690cce0aa464e403f801a11c4007801507a6044c26a876901fe0aa402b401583e219a43338ca8801b0694044800d0cc200540d88a6a802b0224007800b018e002400a81d30199005600a800d018e002404481d3052e035c09f4015801a0224063800908e20ccc133400d802a031c00684711b52040a00ac1b10112031c004833308e2085a006c0c700120224006803f0fda2cf41998775037208a45a98655127d0036007800b035a038c006801513ce25345c58adf0efe061c80280dc802b038c044809f018e00240d681d301d900360718089013e003c00580c7001206b400680ed21421dd413581b10b6e03cc3138a7f026a03d40c3801522e103d60dc813512da24ac0c7822907e204e2079cbe9124630fc114916a81db0d2c2f1813f095206e40a980c90af61a640ca86270c4a314a071c089013e003c00580c7001206b419980cd0696178c078840901961dfc09d86a681af10dc39740c7801e035c04481d3018d035e0448020818f0f141b3408984a64094007801f0112199c0634089803e0222063c757190102263ab8c2c801f003c0d18088813b03b4010408981120274334865d0ada003a04ec0c701c60224054805f01ae15ec34c8f150f6a00842258629001e03cc8d9809d084d03ce06380e300be022405480d70af61a6478a87b50042112c314800f18a20b4404e8a1081af03845d340a9935219844b940899e82003a020c0a9174d003e0a1800f0082038c06380f50506035c01f800d011206ac079865d178e27d401d8073054604f2079cbd7178a27c40798ae4827b112c8b3818c811302244ab40d7818e010407a82830286035c32e81af01ee248c21b803b089618ec2db8193146e0dec5ba40d7808203d4141800f01c6031c06b81af01ee247c01d844b0c7616dc0c9815106f62dca07ac143001e038c09e80f50cc619745ec413d81c6031c0a1813d086e08cc020837b01ee1bc20a1d095018e07040a1800f0082038c0d78a7b0cc629e20a1c041018e050c0b4818b035e296a0c5c1a111ee0aa44a04169818e07040a1804101c6031c0d7818b02d2198c49081a1886e06fa0b4c91f086e05a20c5c1a10cc625940c58a048343114c501891f182e018e151808f00c505a61bd89be828703dc020c0e3018e010400781430cd219740d08437038e00845ae8bab08960dec0b48a14838f031c0e08040834307044bb4143801e010407180c7028619840d0843703822e1c07082970e5d0706215803a837f0fac09941a1801e25144d48957052e09b4116810f00ba1ba448486d5219235bc3e385d523c1050e007804101c6031c2298ba712e62d641f5803b0af610dc1bd869d0d4604cc508871b17ca432462886271876112c0648071072e0eac0a1841083270f8c3c84151876a28cc0a8879113e1010607180c708e2064c21b800f07d606840df8669170a2f54099837b0082305a0dfc1a107d610dc2388b5b02ea04cc1bd804117cd06861f5843708e2198c3338b59174e04cc1bd8be50083010408940ff88e213540d0866901fd06862d18c1683270f543348667134d062e21b837a81c706cc0714187831e1f62071c0e303a6061a066c0cd0f79038e0c580e2831f01c403b896c83171d5c0c3c0c7007504ce04a8306824f0e5c10a40c781f6061c0638f930b6e0a3c0998453001e062c01080f120de0fac213806d02ae023c2d3818d02e6) (ReplayFast.packedGroup 6 0x174562409984e2026402e86651585086648d8921043223ca111c9f712b62cf45ef82a300d62f8210cc27300b908560fb808d144d084e547822b1501015e1398665057a036402b80dc84232d4c1518a0a841b00b452341fd821207f418d83031bf907f66fa830f1dbd0576146854502b9038607081fd020230c2104c3f9032107f60fe80e1041228ac10680e107f231fc63d868d236507f61088c8d01c2118435c81fc842331ec070820d041228ac070852317f60234115821104e21ad41f98c590082453a108c0e10a4631ec07c8c7f07ce2fec115809501c228ac22d85c100e6083607e8988841303e407041fd8cb6322a0eed1b30d5219ec34a86a703ce023c22d839707ce3c8421c83ab077e03042ec82d705b23e220dcc01100ee264a0bfc00503b905be1fc90e11a6a17b4310861d098212b20a3c2390c4104fe07c800501a2199407b8172826f00140a3410f8cbe0312009c3e70025031658e8b17021e2744062807501fa04fa062c13f01aa0314008857f165201ac15382a316563d0456c410f81f204fa062c07504ee03141f083f9163a2c5c04786b5045a295c0d78afe818b01d458b91350d323c540628b1d22860b4457885231655031689a869904ee117c0628087011a07f457840c59e2a44bc59585230ece2bc456c81b904523dd4205818280eb04dc03a80f911e901d603a817f125501d603a8937018a197c49d40c580ea24dc09b84630dce043c49489330ece249400589270afe199449c400b811a002c0b784a480eb01d449880c502fe24ac09b8181088e24e4312865b12760f443b48107124a24a4493808d094903160bf892b053204dc499859507ce175469b893b041215fc4938013845a01dc0094075926204dc23e83e102fe24ac14c820d126646cc2ca86a90baa19ec69b893b00ea24a41fe892d018a08b4493911b0411031622d8397011e05fc49591b30d5219ec1df86950026031403b8315061e249c48782310a3a3b2a106c3f9026d043e49b813708c61b9c494829f23663c543748665127215fc08789268413196c49c417f820204da0adc34508c21d1c24c838082ab05540bf853902b505fe0bf8c8c840b24bc29b898a83ff24dc1a6898883f7001429e418d832619940c64159800a1352008c159002203e44f8406b88b6023c27c401180d6255c0088ba7053207ec5e48d8b0d4e1a6c87a8bc483f705641fc815900222e9c0358957178a43d434c8f1523662f2422f81fb17ae44bc8608087172e07f62fa83d883f700445d3806b12ae2f1487a86991e2a46cc5e482710ed22e5c046822b0d6a0fcc2f6854b176500460808158801300240084005801200120f8c009058507be004914683d3002485f41e5801241da0f0c0091701077e004838e83bb002465741db8012268a0ecc0090cd507560048bee83a700245f141d18012304a0e6c0091829072e0048a30838f002461c41c1801232620dfc009193506860048c4083270024651418d801232920c5c009141d06160048a4082eb002462541738012308a0b4c0091891057e0048ba482b300245e7415180122f420a3c0091649050e0048afc827f0024591413d80122b0209dc009150d04e60048aca826f002449a4135801225c2089c0091349042e004897c8207002456640ff80122ae207ac009123903ce0048ac881df002455140ed80122dfa071c00916ad03860048c8481bb00244d040d98012325a06bc0091821034e0048a4281a3002463640cd80123132063c009196102a60048cb2813f0024635409b801231ba035c00901fa2f3a022cc7109c2309201dc009189600ec02283f9188901160048c4b01360024047845b00760f840228c27189603f44ba806b0d4e1aa40f386950cf6027c61e8397087a01cc1d583090181027e1f083bf072e30f2035c2d122c2031a01dc0a9013e31140228c3d007601aa054c009013e311462580f9011e284a035c009019a25d46258461013e311407c8a1300e602a40358fd901a2342c1a280d9186501ae004809f189603e402280cd12ea01cc0548a13188a01ac6928e3f01b230cc222834506e501ae00480731426312c2308c451f5a02946868d091a1601ac06c81df186503467ec8e3f00960df2054ce8f01ae397a04fc0091896011461380fd12ea02a461e83f301a230cc16b8e2300b6027c58040d18012312c7aa80a9987a0024625845f008a309c1f980a908fd01160048c4b008a0fdc22f8f990012011417b8c4b07ee03e406885fd1f7217d47df814681a300240228c4b07ee117c30f40458012312c1fe80091896026c61e8009189603f462280d308c60344022847e81b301cc21e83e7072e116c06580d8808b002462283e712ea023c6278c4b088a30cc0228e8f0b32165c2c88e971d323a6c2bb849a808b01cc21e83e708b6039405384931d423dec2ea8e5f1a161654022823d01b5035e7ec8fac81a7002462980d3142603743c28c4b01fa25d406b85652031035e1538d8b0d521a5435381e7011e116432585d501ae30f206ec6ad05a1035e1f3816b00e6056406140d3801203e462540d18012312c23080d1082e40445ad8c3d019a25d407c8a13054601cc06985af1889034e0048c4b187a10bc2ca85930baa16dc28740d18012155c62540cd801203f462540c78686314a054c00918961114224897518660c04328809f1602)) (q (ReplayFast.packedGroup 6 0x1c045f6409f81862f6c0ea80f9013d030e08081d481532fcc0548ec90186351c4fc40c383aa3b2435e8b3f204a34dc5f685d50b2a2faa054c66517e1027e5fa81d501522e342bf809e815327e40ea865b17e608245f5801317d9027e32d8bf280db09cc13e814280c7001401881b10271015e00281388063015c0ac80f702d200c40c2806d02b100c601880630016035a036c06301ae05a414a8031000a05fc1e98d6f032603c42ea809501ba110c27740318062015e0d780f28063004408c8031000a02a2018c00502d200c40c9806301ae0254115806d0dd23c548d9818501e2015a036c06301ae05fc0b4827304564492018c17f02d209cc03180d704560a5415e815908ce05fc0b4827300c6035c11586250dd21bac376869b0d2a00c40c2808d1e8203b40c181b721c217b406c90f501ba0a1c04f80c300da442c256864c813f0f841f9854b013d0466008823901e503de7a080ec818f1d4c0924063800a018c86480f709a9018e063800500c607c426a4063830a031c0bf80110ed2064c22d8119034603ec076806301b9031e0028219018e068c0d78200818f05fc06380f701f6061406e811d0d4e1a6c77e80d8823b0b4489787c903250466002821880fb01f40bb811d023237ea0bcc21503ee2fda0bac4470009040e32b810282bf0a9c8e541358f4607140524113805606d2084c109017602c46dc41099c2a02d46db40e3830e063c4a640cd9352196c4d340998cb6260a038c01100e206e2026c2e323121412021cbf112fe309462f82950fbd00c61d180f101ee00c46d481ef0086196c00281db03a208ac0e0404383de044c0e6822b0fbe06fa018c005000e05a401880cd0362083a018c0071a8e05a2003c0f7013200c4002858709aa0f4c86482b701e219c412f8087000e015c7bd90af03d100c607b8587000a0f4c04c804301ee01340848665219235bc071815f0342074c2ea8625012a08a401880f1019204d2084c0f70056010c332814281533d0426a40999e82013607b80050b0e1352021c0f7000a010c054802b0b0e1d8402685830369013600280430152002415b8f690ec2013428c84ac809b002411c8005008602a43b086711ade3fbc15b8f690766053a021c0f7000a197c0ba402b809a06ac0d38a910356066c0d381ad03be03f407c802b00860264026817b007605e40fe86571526042454d41fd9dfa1a7438d86991e2a01cc22183b507ce0e5c1d581fd00d6458483281570a462cf20fec2d514120b5c037817d142a01041fe833e82f701340bc802b03be03e40d3819b035615fc104815d02f644d434c8f1514ba26d48b08a9282f715fc536415d985608445058ba103c630da026c1790132010c01581df01f203f40d3819b02f601340fe822f04e201748d986a70d3608dc110857f00a901360fe815d009a08cc11bc57f0b8508ce3ef8aaa809b07f422384410e5e08cc3ef865f156e2afc0268a728467111c2bf8181096d08be4dc84410e5e15fc4d841fd85260b2419a417b8356066c0d381ad03be03f40fe809882f302640ef80fd034e06ac0bc822f122904261fc9027094217b43db81090d12152c82b84c70c3105e60ef844701f203f40d381ab122a23cc230847f0afe0fe448889190026246a04cc1df01fa06b40d3891f01320a3401581ad01c2077c07c819b035605e45088b59088e18ec2db8c3b0546110403985930302310a0bcc02b035a0384220809903be03e40cd832b0e5e15fc0084099835a077c07c81a7137e069c0d681df01fa247c0d581a7035a2a5c01581ad01c211040cd81a703be03f407c8a670546010c3978011050a05e456782710cb602643ef805d192105e6567865b01321f7c64f83f9048217ac2918e6f0a0e1ebc0598f490d2607d204cc22b15a2148c5444043835a069c0cd809914ce00ac0d6809902f205ec0ef80f901fa069c0cd81ab0466010c5678237047a08ac5448523099d08f60708273065608f402e8ead06ba08fc4c9899b07e60c7c4bf423f86561f7c6489019063e079462f423d92121f7c5194237937e08dc34c8f1522c20fe45614237957643d448f423381f228444b98043007608dc11986a722c20fe4621423784661a9c8b084612032310c23f85af1d5a079461242338d363bf461d409982f205ec0ef80f901fa06b40d3819b0356010c04c81fd83fa199453441fd83fa08be332892083fb0a5c0fe87df045619942678523151507f63328abc8133077c07c8179035605ec021802b01fa06b40d3819b013105f660f8b4f12d2281c03982a302f9079618086770051026601d86571536148c7568099063e0fe4250867700522a320becc2112d2116c04791ca823305dc1868e08807300e4389811882ef01f408e8323061637f208ec327064a0472015c1df088a03f40d681a7033606ac3a38fd51eaa3eec6d7817702f605f42a38499095a1a1c1a284610056097412f402b89e600ac2228369092a16ac2d9839d04d23e5c15881f50476186a0efc1ab034e06b40fd405780ae05d409a81c7034209fc103405783ca015c0ed81c18fbe070203ec07d23160ca41898ef482330c3c0ef4109849e429a075c1fd0212046407542279b7e370c18c8dc68433425426a4099844e026448a89b515222a4c10c803a813308ac04c422792262a0c5458a85136608663cf806a8133086413880991382) (ReplayFast.packedGroup 6 0x54403187670ed2078400581d080c701542c38007000a054401d822d04da034c02e818c80ab001402a81af0271015602a8009035e068c003803f0662080409e80fb0276116c07a84ff01fd015600281af020604e2024c231083207ca022c33d00fa004a021c33901d6004a01ec2d70027004c021817300aa30a40228c21204e093c12c8767169e0e8c29184a10bda0fe460f803d01320124613827f21e21a8c3bd85711f9e09046128e6f183a1ebc0598403085210fc0518b9d15ea16dc0e2811f03e90116009804300aa30a40b9852300c60ed402180130092309c01e8099013e011450390650d4e1a6c7ef8af5033605f2031c04300263074009804302e611141da803d01320124613844304fe015461484630c56307c03983e721e21a6434e8f150e36018c0b380cf056e2e7406f836d1ed2097c737812b05a6132c033860680c7010c0098a0702e60154614846322c2449c5a740498026010c0b9803d00910156009804300aa027c15080631842176c0228a070b2a307a031c013008605cc03180f9140d018e0218013183e117402a809f007a026403184ff184d018e0218013041205ca02ac043002601145038173007a0154613857f01421a6478a912f010e0b4461085f507f218ca02ac0430026011450382a708ba05cc01e809900aa30842fa83f90c66021c27c8c1e80ab00f404c8013008601ac60f40458026010c07c8172808704040d780ee807b03f400980fb02e5004e02a80fd0086004c01e813f00aa148c034857f013e0fe4273807f09a208ac0538a1b1c6d010e02a8013007a04fc0228665001a148c07e8042802700f400980630cca31d2031c0550026018a021c03d0b0e010a034c1d700a900f60228055007a01a45b1808118ca0fe407e80a88103015407e803d00d2317c02a8523013e0264138804c80d3011402a8523167e027c00780fd01323c7c812805504561f7c62e805d01f2286201ec0450026015401e8b6518e6318c1da83f9052e003c07e8c75013200643ef8bb504562aa4767851d028d01167a0801300aa00f4022820918e9018e104803c808b004c3328c7300aa00f422f804480c33c3c1238080808b0d940c040138cbe004c0078055008a117402a806108be0a6c32d83f918c211fc07e80991e3e43c434c8f1501d23dd40438337013d018602a80fd01323c7c030865b18ce0b44353869b21e23182030c055008b03e432d8a208027190c02a82bb008a08242bf80f918ca2ecc0098a1e80ab00140688665006206c4077404981f201240808c1e8093026421e804900aa04045038b4f06f6082461040558afe0152024c57f009201560808b9c8093026489a86991e2a04045038a8d1e8230a4168912f218230840438483013d004e0098c5e807b00f404c80fd013500f6634809b009231d4223857f176a09dc63183e7087a43c43c881330d3a1a6c2db809f0d2a1bac01e8ef10c7630a45848251045a01941a8808716ca3a8c5544049813601240808c28809b02541158206809331a404d84d7053201ac6314023a1aa43c200dc2270036395c1938e5a80370c8418d8e60801f18c42c38063088e3fb43188587001e018c2bf84470036100414187d4803718c42c3800f00c60ff4104857f088e006c850804d004618c42c380630afe177a011c6310b0e018c0d881b301f2029c07e8022803718c42c3800f00c60ff41f0820901f2029c2bf80c304d60a3c141865300fe01242d2854d231206940d8801b02f2084c06b40498c62161c00780630afe0a3c03f828307fa082407c80a70a2a1474308877505c6008e011801b80aa006c02489b3012a26ea024c08f011a2a12011c1790426015471b401b822a38f2007c0910a9214fc0868005088e0374052800f0a1a184430b80610c76070c127821b043a012409a400f812200142a680a507fa46241f081230a9e06c410481b301ba111c2a4853f021a14c405581a5001e021c07e802301d601a4112840104d6035c07689b502ae006a076c3350035035e0768335057a035c3758a25074e2402076c96b0d6a057206bc05d155901a60348293003626e4547848b155a08dc02e401b803626b44da89af0fd623ca00dc05500362454491891b03ba246200dc4410036036489786a70d3646ac1108a4c80470014091820901ba03f405283fd0122153c0d881a50a9a06cc29880d70132297c54687eb149d006e2d3824908ba116c5e6400f800a048c2ef80910a9e048c00281b1034a152429f810d088e0294007900b0a9a0ff48c48121041206cc07580fd01321344011827b04e22bd2007c01b001d02960f5800480d3402c10f821b009601a405240dd81f2001206cca7d045a2a6a048c0c3034a00140ba8f791e6e169430980908187030c00240918c221814128824f0121030e061859f1ef1008e1fe83e10afe161c07c80d70882036c34e8695136e38ec7208e350046030206bcc1d18aa2eb450b801318ad030e2e285cb058102a60eb8523052e010e04c809f04561f7c15d80430cca318204cc10b013204044b44099815223fc04c8981021615fc4a7826d045a0174104897a813302644b481010215026604c810b0186148c04f40c3813219944bf86311e3e02a447f80c3204a25ea061c22b00b902a607c810a813f030c5ed80a9013e075407c89f901fa030c5ed81d707c215fc1048b8d09a2))) (q (q (ReplayFast.packedGroup 6 0xfc00680d500aa0014138804d000200444f2865f0a4627d2000c005087a43d434e871b205a16dc77782510d2a1a7c33e86c507ce0e5c2fb8271009a008c298863101a200ac116872f00ca0ee41238245052e0a6c0458093004a05b408280ef02e2016410580010d061e1c02981d90026166c2b286531386067c19a40ef93aa27144d6812f138d003606880f101de10f41f380d10e5e049c006819f138103c60688061005628444e489e722e600ea011c43d000a111c7bc8f370b6e09ac01140ef802219944f940ed81ae0012075c1cf22bd015e02b8004815702ac0098e0481cb1d040a740d381a63b32054c0b101523ba2069cded01623b0a068c0f90009033e115891280f707fc03a853904090086030802b0076008457f853702c6038203bc27104de01d202ac03f00e601dc47c40359c0217ec705401d800a11140728175082a03e4080847d0462034c00e803b00aa195c03d80cf01a217d417e83c90c3a021c2db80eb007a00fc61d912f006a1a9c1b08af881d730ac504807308ba057a03dc175000a040400e803b01ca111423e80eb0462034c02a865701f217d41e48eed0c3a021c32286470c923bac299806f187613e44b940558ed230d402a8c3f12ee3c7401e869d0e360ebc2db85f50c3900760698231000a1da423e844501ca01ec32d866501da038464f89a90bea187401e80731dfa16dc00e40ed80f600143b4844501ca196c01581a5036229ac4918a59058e2ad203dc0d301d600143b4847d088a05d403d8ca1191e00f47708063196a06c4569407b81da197c11880050ed211f407c80e502ea17d430e83c9010e03bc4d3820d00f643d2077c533203103b632f8231000a11f40ba8c9d0bea188428e8abc81a708c4002876908fa05d403e80ed01de32842fa861d0cbe034c64e40ef81da0014222807d0ed2039420b8413082a196c33280d118fa265c64f82fd006a404458c82c716e903b6002807d04621da423e810102ea00ec61f85f50c3a195c61d80d38a66034a075c005088a08c48cd40e9846206f40a5814523524562072c4490009037e01580d701bb11147dd8daf0a0e156a02bc46100ad035e0ad8fba81a7117c6ca40d188be0fe48e040cf92da00f44b540c794fe08a4536406d95221e4448a406981fa0012030c1010009017e030805f0cbe01a2030ccad0d6e311a02bc6fb0b3e3eea024c53900c100fe0e580c7007e072c29189fd019e282c01589cb009227ac0e580fd00e2240a024c08100ad00fe51b803f0091015e51a803f1466033c3328a0a807f072c0368a37007e272c02b80c6807f072c080803f1415033e08081ca818f0404505406d83960404505806d0056272a01fc06d007e28da036c1cb0d7a276407e8903001e28d41638757144900fe007803e80af072c01f8ebb0093197c519403f8cb628d2017c161009100263a281f2800f09fc13e8074800b001c0d981b100ae00ac0368009000a005c0038d47005e07a409e805d007d001600381b30362001410b40098012001c0d9800503620694100821681871df436381290329015e00381b100ad02ce2cf8fa680a70c0402940138642004a058c31b002502ae18c801281530c9400940a387da004a050c3150025027e1878012813b0c34009409b8612004a04cc2ef0025025e193801281230c8c0094039861e00e2040c57f000901c611581ec80d31adc65440319476005c4cd8c0d0062310a00bc06908ce0fe40cb806907461d9c69a83f90a46005c23385ed04823f3c8128081037611fc20a86011f7202cc7a380131f7e46d40488621013a079404b807103320e241ae8dbb017a426204bc0971cb20d747268dc51cbe12f47244097812e393c05f8dc2812f0c9418b8dbe8123184c0144089862e004a040c069204e096469a83f90a46005c19885ed0c3a18643d184ad0a3208ea034d025000d005e81280070bda0fe400b83a30a46119c0b2847e802f17b41fc8107204e09641278d3521c201a400b804109d214842e782be80d308e40b74017802e1862018c03104e208ac0468abb0a5e0fa456183e107e617b42a5801280633d0413880d5006208ac14f81f901ca01743ef8c9116e61edc69a824100d2002c2bb8fbf1ef60044349811680fb0fcc0094069806209c4115829f00ba1f7c58b8c911e1e0fe47e780e0800f001c018405580aa25da033c58500ce02c405d8dd480cf397c71e80b51b8500a6014833f0025018e1c4801280ab01cc61f404f942a311c5d58c3502ae078a00dc01300361cfc37e40078b0e001402a84d5000e00ac004823900d1001e2c3800500aa13547a080550b0e001c02786650316018c0e9807d0056001426a80670942068404b846b0c9a1bec2478f6b01020502033c055009e19940158587000e062c03181d300fa001426a857700ce17b40a081a10a32025c040848f2202031c0a74081831617b40d0845b0a321754004811b0b9e134c31182d507c2071c21d8397011215841e040678012019c28c820280fb01542c381fa80d33d040da406784be12b42f285c72352052c30d40638b0e001402a8218809f161c02a81fb033e161c00280550076001c069804f031a46cc78a86e903c200ac09b8351043208ac0e8404f8056018c2c3800500aa438426a85ed204e12840fd804f1ed617ac256811b0f25018e2c38007000a034c02a84d50076) (ReplayFast.packedGroup 6 0x32d487a87df0d320894116822b1e2a133c0088c17225e04b404381451ead000e1fc80048003000c00081a503620344015800500ae01a40078007007e0f9c1cb800921ea17dc34e871b02d616dc00987df044a162c01e89b880270a4c84383348013003c479800780ee46cc02e86a70d36001c49080cf0cb6148c4914007a1ea29845558abd058e2942001c003011e116c000800500c20024009912f0d5219ec034800f0076001c4b68f7707ce0e2a009c0690012000c00081a5000a018401586f900262c0a004c00100ae0022009c08f02ae30fc4bb80e720c5002600483e1000600040d280610056001407e808f08b6005415191610d4e1a6c0a48d370baa43dc0094015927e2b5c5ae8b5304f6429403c401392da2be47ef8c2a801301a400081b100c2003c01d8915000f000c047912f0d4e1a6c153800100c200ac0358af91fbe015c61540038002034403087028003001400080fd00490006002800907fa00ac00380810006123c000808f076a03440348013014e124c1318f7b05ca034c00a80430096006c05c8df70156383a00ac60b0c22009c0748ff6801300b41f3800900060054003808100020344030802b005e00840aa865f0d9900be040848f011e0ed40178ddb017e39fc11c84ce805f020424780a70926098c019804b1f5a00bc0148fc91d5a07ca017c51f210a00bc0894033810200ca016c009000e020400a8061005a00ce022851f099d00b61da80d1000e00040478081002a000c00280fd005a098c015848f00963eb401280471c1500960018015000e020400083b5005600840aa807b2366043c353869b1fbe0092016c02b091e386c7478e9906b600840aa80258cbe0382004c3b50002023c00180a300123ddc00240098f1a00a42768de71d063a3c0588dd68007001400380fd002a0204000808f01a2018401580030012008e7dd80b31fa900261fe83711e7a00a4248814c80070d3c1da8f55201e000c24982631ef60022001c0a3076a403c01186bb000600cc39f8025004e3a246eb8e2f013200e2013c617022100967478617015d008e04080231baa3a440508e87004a133a011c0810392008c6ec809f099e3a2c012c23901c9008e04e80971b9a36e46e9802709661d046e7859909ba0e9200ac007010200ac00280dd076a03440028523014e0004047802b000e0204247801500420184749801307fa010474c8e9d07ce166461d40139bb63a4c0098097013e1e343288e8a802b00ac0038081091e01a41da80d1000a148c0538001011e01dc011805d044a376c05f8e9907fa0052011d1b30d4e1a6c03b807b00ba43d41158037180d007e0108015a336004e7428e930162376a006c0050102037a003c00100c200ac0028013001a008c0038069002a123c00f80050056035c2474015800a3eec00a401f88b60ed40688061000a190c29184eb003e009411180a3074225b200ac069000e0004002802b00c2004c0068023011e0ed40688021002a148c053807f01c6390a00ac3b502ae362c353869b002a195c0a44007800a03f4003402384e6017411686650021001e0cf8005005601840008013001a001c0118915004b0184071808f08b600148e58f1d054e0a7c34e801f0e36059c61f852317bd008e8d9805d0d4e08b434d89111dfa29ca00ac0c512e63f7c07040138046190c00983b500d2001400080610056038c05283e107fa00540cf8025072e0a9c313808f08b6032c16885a70d4e1aa40f386950cf603041df809b07560ebc21e8075129a03ac49f401587c2018407182a7000a111c047845b00561d3c2d38a91072e0184071807f011e116c11282d10d521a5433d80c1077e027c536801500d90096068806112da03b40ae402380260ed403480050002023c06880610046009429180a700fe038c71b84e703ad00961da8069002601844bb856d00c2034401240238002116c1da80690026007c0688061004603644bb819f004b03b40274023845201840028523018e256c5ef819f087a0dec59e401f80c200ac002894d15be2eac13d852317162e8436b8f74802701a4000802b236601dc353805d0d3608ac11680110cbe004c0028523003e252a009c22d03522562006c03b15ce0174115822d1732004429191d880030004006801300d20ed40688061000a242447e890b11f208b4012890d0a46029c47d803f00fe015404a83e7004638fa012c06101a2197c47e40138002034403080691212199447e400d800203440308005001a03f447e400d80020034068800501fa1994484400d81a2020400280fd121500060008081001a00ac030915100260a5411582bd0dd61a6c012401380c203440098004804b034487a803e8027004c5238a050cbe148c52540138cca00b429185a2801b02040688061001a01bc50a400d80c20344508802b139200ec29b83b5000a148c0538131007e0f9c00683fd09d6123c74c400d81a20184508802b139200ec29b8013005600140068e928027001403080d1142200ac03180dd1411003606e848e800303541da80d100c2001401f807f00aa0f9c00680011422279c0098a150a46029c09889f71c7e08a4011c4e71c6d004e03080d113ce00fc04189f708b200ac4e4827b01aa00141f380c9033a1e4434c85b71dde093c4da862701a2018401589c9033e08d44eb82a502a6159c061400181a2)) (q (ReplayFast.packedGroup 5 0x67c007800300022b0c00382990016067c00480010006001433280810026324a005c00f000e0004001800b16f219940408b7a801703440018001001e018400280810016017c29180308017020400380d1000600043078009001e018401580050cca324c58f87df00be10a41158523001a2ff2004c00f000e03440008003000a24144cd8015033e250c005895301020022005c00b0cbe1cb44af40158002000c48d400f8002000c0d8891b001e001400380d1000600040d2860f03622adc009c7df002a2b14291865b158d001e000800300c225bc00b80010056000c0308afb186e120434c8f1501a228340038c4721822f8400c8c4302262d5411a81530ace0622003c007000a0ff4000802b0006018457d8c3709021a7434a827b01a228341f0852317c2029c04685530d6a2e8c112808115263d0406f8051003d001e000801300060184002802b00d225bc00b80070033067c5494017800200ac001806115f606940078b550076054c02b840f1859004e0008003000a004c0d8800f0df22b1c32d8ac4802b08ac542401381a20004001806100d200ac002801308c6148c7cc8031002a005c33281d71339005e00180d10002107401587df04562a145768bf7033e10a45a240159626263c6008c7704560122009c0030002018400281eb00bd0026332899c800f2bec621896f16aa10a43874003800a000c0c880150012000c1db80068013000c00280070012168480c4009800a001c0018009032206c4014804505c613341e580290ce6019c17184cd0a62004c03e810906b62aaa009c067002600d47068ab28027025c00940098006001422f847f0006001400380090b3e4062004c00300123c0470585af012e02a43288f088013001400380fd034a01840158009002e16bc03e401792da30ac57c808516a500260028003000e03f40688009016e02f405f8ddb1b921ebc03f801d0a3604b2004c007034a034400b83350056001407e8077085e0af42d7807d007e00247028089012237dc3288e0e802b00140158445068a008c1b740139cca02b474b40098dd61a6c3748f15017602d406d912f132d001e0038003000a117c030802b01fa11fc2238445002e172400486650cae2c0c26f8c35187e016c031807d1c490026015848f00c200ec32f81551942323c03e80631e01001e00280fd000e018461d80d11422005c62882a708ba004c01d8003000a25cc03984ff23962f9404385f50c65001e00280fd0026005c066801701a2004c10680610006002400340138006064400240098532005c001800508be196c00c8c9f00221f7c1158ad1183204b428f801d08fd001e14c8017193a) (ReplayFast.packedGroup 2 0x1407e8003000200ac0028007001e0024005800d053200445898bc100e230042918c910cbe3252008c0030002001421e87df0e5e08ac0088b930cbe148c5e6400d801600240038003000203440158005007e27344f6843d00e21cbc4ff85230d61002e001800101a2002c0cf89bb0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28543 : (runProg 6 (evenMask 217) (s28543,get4 s28543 0) p28543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h64 h72 h76 h80 h88 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28543 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4306 u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1369,Z5253,Z1369,Z1369⟩,⟨(R u45 Z2298 45),(R Z5687 u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3045,(R (R Z6856 u68 68) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4550,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1527 93),(R Z5354 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z5805,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,Z7349,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5064,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1818,Z5462,Z1818,Z1818⟩,⟨(R Z2649 u60 60),Z6193,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3644,(R Z7798 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z1148,Z5155,Z1148,Z1148⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),Z5579,(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6588,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4379,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1411,Z5275,Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z5711,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z6987 u70 70),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z557,Z4603,Z557,Z557⟩,⟨(R u29 Z1566 29),(R Z5376 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),(R Z5852 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3456,(R Z7493 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z931,(R Z5086 u20 20),Z931,Z931⟩,⟨Z1834,Z5498,Z1834,Z1834⟩,⟨Z2677,Z6260,Z2677,Z2677⟩,Z3715⟩,⟨⟨(R u88 Z1234 88),Z5183,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2150,(R Z5601 u106 106),Z2150,Z2150⟩,⟨(R u88 Z2873 88),Z6656,(R u88 Z2873 88),(R u88 Z2873 88)⟩,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4462,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1470 29),Z5303,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),Z5738,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3209,Z7182,Z3209,Z3209⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4675,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z5403 u20 20),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2550 113),(R Z5988 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,Z7691,Z3506,Z3506⟩⟩,⟨⟨Z1019,(R Z5108 u106 106),Z1019,Z1019⟩,⟨Z1871,Z5523,Z1871,Z1871⟩,⟨Z2764,(R Z6420 u104 104),Z2764,Z2764⟩,Z3763⟩,⟨⟨(R u93 Z1287 93),(R Z5206 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,(R Z5632 u106 106),Z2212,Z2212⟩,⟨(R Z2970 u60 60),(R Z6755 u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4207⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4518,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),(R (R Z5333 u20 20) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5772 u106 106),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 Z3274 64),(R Z7266 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4714,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1751,Z5434,Z1751,Z1751⟩,⟨(R u49 Z2588 49),(R Z6074 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3591,(R Z7741 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1083 93),Z5133,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,Z5546,Z1946,Z1946⟩,⟨Z2785,Z6520,Z2785,Z2785⟩,Z3848⟩,⟨⟨Z1343,Z5233,Z1343,Z1343⟩,⟨Z2242,Z5657,Z2242,Z2242⟩,⟨(R Z3021 u60 60),(R Z6809 u68 68),(R Z3021 u60 60),(R Z3021 u60 60)⟩,(R Z4258 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4326,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1383,Z5259,Z1383,Z1383⟩,⟨(R u45 Z2303 45),(R Z5692 u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3082 124),(R Z6863 u68 68),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u12 Z515 12),Z4556,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1533 93),(R Z5359 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2497 49),Z5810,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3357,Z7363,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5069,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,Z5472,Z1822,Z1822⟩,⟨(R (R Z2653 u20 20) u60 60),Z6206,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3656,Z7818,Z3656,Z3656⟩⟩,⟨⟨(R Z1170 u24 24),Z5161,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2042,Z5586,Z2042,Z2042⟩,⟨Z2841,(R Z6608 u104 104),Z2841,Z2841⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4406,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u12 Z1416 12),Z5280,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2325 109),Z5716,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7016 u70 70),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z562 u76 76),Z4615,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1580 93),(R Z5381 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z5858,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3463,(R Z7539 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z936,Z5090,Z936,Z936⟩,⟨Z1838,Z5504,Z1838,Z1838⟩,⟨(R u113 Z2714 113),Z6272,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3722⟩,⟨⟨(R u88 Z1240 88),Z5189,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2157,Z5606,Z2157,Z2157⟩,⟨(R u113 Z2921 113),Z6674,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4171⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4470,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1476 29),Z5309,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),Z5743,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3218 64),Z7208,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4686,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5408 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6004 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3538,(R Z7705 u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u88 Z1026 88),Z5114,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u109 Z1906 109),Z5528,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,Z6432,Z2771,Z2771⟩,Z3793⟩,⟨⟨Z1307,Z5211,Z1307,Z1307⟩,⟨Z2223,Z5639,Z2223,Z2223⟩,⟨Z2979,(R Z6759 u68 68),Z2979,Z2979⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4530,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),(R Z5338 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z5778,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3284 64),Z7275,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4719,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1762 u106 106),Z5442,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2602 113),(R Z6084 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3614,Z7749,Z3614,Z3614⟩⟩,⟨⟨Z1114,Z5138,Z1114,Z1114⟩,⟨Z1956,Z5554,Z1956,Z1956⟩,⟨Z2815,(R Z6540 u104 104),Z2815,Z2815⟩,Z3857⟩,⟨⟨Z1351,Z5238,Z1351,Z1351⟩,⟨Z2247,Z5662,Z2247,Z2247⟩,⟨(R u124 Z3029 124),(R (R Z6831 u68 68) u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩,(R Z4271 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4347,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1395,Z5264,Z1395,Z1395⟩,⟨(R u45 Z2312 45),Z5698,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3092 124),(R Z6875 u68 68),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u12 Z520 12),Z4571,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1552,(R (R Z5366 u20 20) u106 106),Z1552,Z1552⟩,⟨(R u113 Z2508 113),(R Z5839 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3432,(R Z7371 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z883,(R Z5075 u20 20),Z883,Z883⟩,⟨Z1826,Z5480,Z1826,Z1826⟩,⟨(R u124 Z2662 124),Z6214,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3675,Z7846,Z3675,Z3675⟩⟩,⟨⟨(R u88 Z1179 88),(R Z5173 u106 106),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5591 u106 106),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u64 Z2848 64),(R Z6620 u104 104),(R u64 Z2848 64),(R u64 Z2848 64)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4430,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u124 Z1443 124),(R Z5293 u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2330 45),Z5721,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3158,(R (R Z7087 u71 71) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u12 Z569 12),(R Z4655 u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1592 93),(R Z5386 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z5865,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,(R Z7543 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z979,(R Z5095 u106 106),Z979,Z979⟩,⟨Z1852,Z5512,Z1852,Z1852⟩,⟨Z2734,Z6284,Z2734,Z2734⟩,Z3737⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R Z5195 u20 20),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2161,Z5612,Z2161,Z2161⟩,⟨(R u113 Z2934 113),Z6692,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4182⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4495,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u93 Z1485 93),(R (R Z5320 u20 20) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z5749,Z2382,Z2382⟩,⟨(R Z3260 u128 128),Z7245,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4695,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5414 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6016 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3566,Z7713,Z3566,Z3566⟩⟩,⟨⟨Z1042,Z5118,Z1042,Z1042⟩,⟨Z1925,Z5533,Z1925,Z1925⟩,⟨Z2777,Z6496,Z2777,Z2777⟩,Z3799⟩,⟨⟨Z1316,Z5218,Z1316,Z1316⟩,⟨Z2233,Z5645,Z2233,Z2233⟩,⟨Z2990,(R Z6768 u68 68),Z2990,Z2990⟩,Z4231⟩⟩,⟨⟨⟨(R u12 Z471 12),Z4535,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1503 29),(R Z5343 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z5784,Z2435,Z2435⟩,⟨Z3319,Z7315,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4732,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1787 u39 39),Z5450,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2612 113),(R (R Z6140 u71 71) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3619,Z7761,Z3619,Z3619⟩⟩,⟨⟨(R Z1119 u24 24),Z5143,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5567 u106 106),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u103 Z2821 103),Z6552,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3873⟩,⟨⟨Z1356,Z5243,Z1356,Z1356⟩,⟨(R u12 Z2255 12),Z5668,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u124 Z3033 124),(R (R Z6840 u68 68) u104 104),(R u124 Z3033 124),(R u124 Z3033 124)⟩,(R Z4278 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4354,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1407,(R Z5270 u106 106),Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z5704,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6921 u70 70),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z550,Z4587,Z550,Z550⟩,⟨(R u29 Z1556 29),(R Z5371 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R Z5845 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3451,Z7378,Z3451,Z3451⟩⟩,⟨⟨Z922,(R (R Z5081 u20 20) u106 106),Z922,Z922⟩,⟨Z1830,(R Z5493 u106 106),Z1830,Z1830⟩,⟨(R u124 Z2669 124),Z6228,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3708⟩,⟨⟨(R u88 Z1229 88),Z5178,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z2121 109),Z5596,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2857 64),Z6640,(R u64 Z2857 64),(R u64 Z2857 64)⟩,Z4147⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4447,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u124 Z1454 124),Z5298,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2334 45),(R Z5733 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3205 u128 128),Z7178,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4666 u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1604,(R (R Z5398 u20 20) u106 106),Z1604,Z1604⟩,⟨(R u49 Z2530 49),(R (R Z5960 u68 68) u71 71),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,Z7583,Z3500,Z3500⟩⟩,⟨⟨Z985,Z5100,Z985,Z985⟩,⟨(R (R Z1867 u68 68) u104 104),Z5519,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2750,Z6382,Z2750,Z2750⟩,Z3759⟩,⟨⟨(R u29 Z1255 29),(R Z5199 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,Z5620,Z2198,Z2198⟩,⟨Z2956,(R (R Z6715 u68 68) u70 70),Z2956,Z2956⟩,Z4195⟩⟩,⟨⟨⟨Z255,Z4506,Z255,Z255⟩,⟨(R u93 Z1489 93),(R Z5326 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z5757,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3267 64),Z7250,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4704,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1730,Z5427,Z1730,Z1730⟩,⟨(R u49 Z2577 49),(R Z6060 u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3575,Z7725,Z3575,Z3575⟩⟩,⟨⟨(R u93 Z1070 93),Z5126,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z5538,Z1937,Z1937⟩,⟨Z2781,Z6512,Z2781,Z2781⟩,Z3829⟩,⟨⟨Z1327,(R Z5228 u106 106),Z1327,Z1327⟩,⟨Z2238,Z5652,Z2238,Z2238⟩,⟨Z3016,(R Z6773 u68 68),Z3016,Z3016⟩,Z4246⟩⟩,⟨⟨⟨Z478,Z4539,Z478,Z478⟩,⟨(R u29 Z1507 29),(R Z5348 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u64 Z2452 64),(R Z5797 u106 106),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3327,Z7327,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5060,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u103 Z1797 103),(R Z5457 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2616 113),Z6172,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,Z7776,Z3635,Z3635⟩⟩,⟨⟨(R u88 Z1132 88),(R Z5150 u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 Z2015 103),Z5573,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2828,Z6576,Z2828,Z2828⟩,Z3878⟩,⟨⟨Z1360,Z5248,Z1360,Z1360⟩,⟨(R u124 Z2274 124),Z5675,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3038,(R (R Z6848 u68 68) u104 104),Z3038,Z3038⟩,(R Z4294 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4307 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1374,Z5254,Z1374,Z1374⟩,⟨(R u45 Z2299 45),(R Z5688 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3051,(R (R Z6857 u68 68) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z510 u106 106),Z4551,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1530 93),(R (R Z5356 u20 20) u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),Z5806,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,Z7355,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5066 u106 106),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1819,Z5463,Z1819,Z1819⟩,⟨(R (R Z2650 u20 20) u60 60),Z6200,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3645,(R Z7800 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z1160,Z5156,Z1160,Z1160⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),Z5580,(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,⟨(R u103 Z2833 103),Z6592,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4399,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1412,Z5276,Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z5712,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z6994 u70 70),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4606,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1567 29),(R Z5377 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z5853,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3458,(R Z7514 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z932,(R Z5087 u20 20),Z932,Z932⟩,⟨Z1835,Z5499,Z1835,Z1835⟩,⟨(R u49 Z2682 49),(R Z6264 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3716⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z5185,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2151,Z5602,Z2151,Z2151⟩,⟨(R u88 Z2879 88),Z6660,(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z4166⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4463,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1472 29),Z5305,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2339 45),Z5739,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3211,Z7183,Z3211,Z3211⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4676,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z5404 u20 20),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2551 113),(R Z5992 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,Z7692,Z3528,Z3528⟩⟩,⟨⟨(R u88 Z1020 88),Z5109,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u45 Z1880 45),(R Z5525 u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2768,Z6424,Z2768,Z2768⟩,Z3764⟩,⟨⟨(R u93 Z1293 93),(R Z5207 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2214,(R Z5633 u106 106),Z2214,Z2214⟩,⟨(R Z2972 u60 60),(R (R Z6756 u68 68) u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4519,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1494 93),(R Z5334 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),(R Z5773 u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3278 64),(R Z7267 u104 104),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z722 u70 70),Z4715,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1759 u106 106),Z5438,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2589 49),(R Z6076 u70 70),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3594,(R Z7742 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z1091,Z5134,Z1091,Z1091⟩,⟨Z1947,Z5547,Z1947,Z1947⟩,⟨Z2786,Z6524,Z2786,Z2786⟩,Z3854⟩,⟨⟨Z1345,Z5234,Z1345,Z1345⟩,⟨Z2243,Z5658,Z2243,Z2243⟩,⟨(R Z3023 u60 60),(R Z6813 u68 68),(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R Z4262 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1388,(R Z5261 u106 106),Z1388,Z1388⟩,⟨(R u45 Z2304 45),Z5693,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3086 124),(R Z6864 u68 68),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4563 u106 106),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1534 93),(R Z5361 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),Z5812,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,Z7364,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5071,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1823,(R Z5474 u106 106),Z1823,Z1823⟩,⟨(R (R Z2654 u20 20) u60 60),Z6207,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3671,Z7825,Z3671,Z3671⟩⟩,⟨⟨(R Z1172 u24 24),Z5163,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2044,Z5587,Z2044,Z2044⟩,⟨Z2843,(R Z6610 u104 104),Z2843,Z2843⟩,Z4123⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4422,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u12 Z1419 12),Z5281,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2326 109),(R Z5718 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7017 u70 70),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z563 u76 76),Z4619,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1583 93),(R (R Z5383 u20 20) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z5859,Z2522,Z2522⟩,⟨Z3464,(R Z7540 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R Z959 u20 20),Z5091,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1840,Z5505,Z1840,Z1840⟩,⟨(R u113 Z2719 113),Z6274,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3724⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z5192,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2158,Z5607,Z2158,Z2158⟩,⟨(R u113 Z2927 113),Z6676,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4471,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1477 29),Z5312,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),Z5745,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z7216,Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4687,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5410 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6008 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,(R Z7706 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u88 Z1028 88),Z5115,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5530,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2773,Z6436,Z2773,Z2773⟩,Z3794⟩,⟨⟨Z1309,(R Z5215 u106 106),Z1309,Z1309⟩,⟨Z2224,Z5641,Z2224,Z2224⟩,⟨(R u124 Z2983 124),(R Z6761 u68 68),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4219⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4531,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,(R Z5339 u20 20),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5779,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u64 (R Z3285 u60 60) 64),Z7285,(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4720,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1763 u106 106),Z5443,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2603 113),(R Z6088 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3615,Z7750,Z3615,Z3615⟩⟩,⟨⟨(R Z1116 u24 24),Z5139,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1967,Z5555,Z1967,Z1967⟩,⟨(R u103 Z2816 103),Z6544,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3861⟩,⟨⟨Z1353,(R Z5240 u106 106),Z1353,Z1353⟩,⟨(R u12 Z2249 12),(R Z5665 u106 106),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3030 124),(R Z6833 u68 68),(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R Z4272 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4350,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1396,Z5266,Z1396,Z1396⟩,⟨(R u109 Z2313 109),Z5700,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3093 124),(R Z6876 u68 68),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u12 Z521 12),Z4572,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1553,(R Z5367 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R Z5841 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3433,(R Z7372 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R Z906 u20 20),(R Z5076 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1827,(R Z5488 u106 106),Z1827,Z1827⟩,⟨(R u124 Z2663 124),Z6216,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3689⟩,⟨⟨(R u88 Z1181 88),(R Z5174 u106 106),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5592,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u64 Z2851 64),Z6632,(R u64 Z2851 64),(R u64 Z2851 64)⟩,Z4139⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4435,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u124 Z1446 124),(R Z5294 u106 106),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2331 45),Z5723,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3169 64),(R Z7165 u71 71),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4656 u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1593 93),(R Z5388 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z5868,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,(R Z7544 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z980,Z5096,Z980,Z980⟩,⟨Z1858,(R Z5514 u106 106),Z1858,Z1858⟩,⟨Z2736,Z6288,Z2736,Z2736⟩,Z3741⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),(R Z5196 u20 20),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2162,Z5613,Z2162,Z2162⟩,⟨(R u113 Z2939 113),Z6696,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4183⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4496,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1486 93),(R Z5321 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z5752,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3261 u128 128),Z7246,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4696,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5417 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R Z6020 u68 68),Z2574,Z2574⟩,⟨Z3569,Z7715,Z3569,Z3569⟩⟩,⟨⟨(R u29 Z1044 29),Z5121,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1928,(R Z5535 u106 106),Z1928,Z1928⟩,⟨Z2778,Z6500,Z2778,Z2778⟩,Z3800⟩,⟨⟨Z1321,Z5220,Z1321,Z1321⟩,⟨Z2235,Z5646,Z2235,Z2235⟩,⟨(R Z2997 u106 106),(R Z6770 u68 68),(R Z2997 u106 106),(R Z2997 u106 106)⟩,Z4235⟩⟩,⟨⟨⟨(R u12 Z472 12),Z4536,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1504 29),(R (R Z5345 u20 20) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u64 Z2441 64),Z5785,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3320,Z7321,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z806 80),(R Z5057 u20 20),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1788 u39 39),Z5453,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2613 113),(R Z6144 u71 71),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3620,(R Z7769 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z1120,Z5144,Z1120,Z1120⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5568 u106 106),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2822,Z6556,Z2822,Z2822⟩,Z3874⟩,⟨⟨Z1357,Z5245,Z1357,Z1357⟩,⟨(R u12 Z2257 12),Z5670,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u124 Z3034 124),(R Z6841 u68 68),(R u124 Z3034 124),(R u124 Z3034 124)⟩,(R Z4280 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4362,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1408,Z5271,Z1408,Z1408⟩,⟨(R u109 Z2317 109),Z5707,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6925 u70 70),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z551,(R Z4595 u106 106),Z551,Z551⟩,⟨(R u29 Z1557 29),(R Z5372 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),(R Z5846 u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3452,Z7379,Z3452,Z3452⟩⟩,⟨⟨Z924,(R Z5082 u20 20),Z924,Z924⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨(R u124 Z2671 124),Z6244,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3710⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5179,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u109 Z2122 109),Z5597,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2863 u24 24),Z6644,(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z4151⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4451,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1460 u76 76),Z5299,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2335 45),(R Z5734 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3206 u128 128),Z7179,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4667 u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1606,(R (R Z5399 u20 20) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R Z5964 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3501,Z7625,Z3501,Z3501⟩⟩,⟨⟨Z986,Z5101,Z986,Z986⟩,⟨(R Z1868 u68 68),Z5520,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2754,Z6408,Z2754,Z2754⟩,Z3760⟩,⟨⟨(R u29 Z1267 29),(R Z5202 u20 20),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2209,Z5621,Z2209,Z2209⟩,⟨Z2965,(R (R (R Z6723 u68 68) u70 70) u104 104),Z2965,Z2965⟩,Z4202⟩⟩,⟨⟨⟨Z267,Z4507,Z267,Z267⟩,⟨(R u93 Z1490 93),(R Z5328 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),Z5760,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3268 64),Z7251,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4706,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1735,Z5429,Z1735,Z1735⟩,⟨(R u49 Z2578 49),(R Z6064 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3578,(R Z7733 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u93 Z1076 93),Z5127,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z5540,Z1940,Z1940⟩,⟨Z2782,Z6513,Z2782,Z2782⟩,Z3830⟩,⟨⟨Z1328,Z5229,Z1328,Z1328⟩,⟨Z2239,Z5653,Z2239,Z2239⟩,⟨Z3018,(R Z6774 u68 68),Z3018,Z3018⟩,Z4247⟩⟩,⟨⟨⟨(R Z506 u76 76),Z4540,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1508 29),(R Z5350 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),(R Z5798 u106 106),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3333,(R Z7345 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5061,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1799,Z5458,Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z6184,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3639,Z7777,Z3639,Z3639⟩⟩,⟨⟨(R u88 Z1134 88),Z5151,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5575,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2829 103),Z6580,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3879⟩,⟨⟨Z1362,Z5249,Z1362,Z1362⟩,⟨(R u124 Z2276 124),Z5676,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3042,(R Z6849 u68 68),Z3042,Z3042⟩,(R Z4296 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4310 u20 20),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1380,Z5256,Z1380,Z1380⟩,⟨(R u45 Z2300 45),(R Z5689 u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3080 124),(R (R Z6858 u68 68) u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4552,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1531 93),(R Z5357 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),Z5807,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3352,Z7357,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5067,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1820,Z5468,Z1820,Z1820⟩,⟨(R Z2651 u20 20),(R Z6201 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3649,(R Z7803 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z1167,(R Z5158 u106 106),Z1167,Z1167⟩,⟨(R u103 (R Z2029 u71 71) 103),Z5582,(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨Z2835,Z6596,Z2835,Z2835⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4402,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1413,(R Z5278 u106 106),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z5713,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7009 u70 70) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z560 u76 76),Z4608,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1568 29),(R Z5378 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),Z5855,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,(R Z7523 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z933,Z5088,Z933,Z933⟩,⟨Z1836,Z5501,Z1836,Z1836⟩,⟨(R u113 Z2708 113),Z6267,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3718⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5186,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2152,Z5603,Z2152,Z2152⟩,⟨(R (R Z2887 u104 104) u128 128),Z6664,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z4167⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4466,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1473 29),Z5306,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z5741,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3216 64),Z7185,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4678,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5406 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z5996 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,Z7694,Z3531,Z3531⟩⟩,⟨⟨(R u88 Z1022 88),Z5111,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5526,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2769,Z6428,Z2769,Z2769⟩,Z3765⟩,⟨⟨(R u93 Z1299 93),Z5208,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2215,(R Z5634 u106 106),Z2215,Z2215⟩,⟨(R u124 Z2973 124),(R Z6757 u68 68),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4526 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1495 93),(R Z5335 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5775,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u64 Z3279 64),Z7272,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z724,Z4716,Z724,Z724⟩,⟨(R Z1760 u106 106),Z5439,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2590 49),(R Z6080 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3595,(R Z7743 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z1095,Z5136,Z1095,Z1095⟩,⟨Z1948,Z5550,Z1948,Z1948⟩,⟨Z2787,Z6528,Z2787,Z2787⟩,Z3855⟩,⟨⟨Z1348,Z5235,Z1348,Z1348⟩,⟨Z2244,Z5659,Z2244,Z2244⟩,⟨(R u124 Z3026 124),(R Z6829 u68 68),(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R Z4266 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4334,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1389,Z5262,Z1389,Z1389⟩,⟨(R u45 Z2306 45),Z5694,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3087 124),(R Z6866 u68 68),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4566,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1535 93),(R Z5363 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),Z5813,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,Z7365,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5072,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,Z5476,Z1824,Z1824⟩,⟨(R u124 Z2659 124),Z6208,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3672,Z7835,Z3672,Z3672⟩⟩,⟨⟨(R u88 Z1175 88),Z5164,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2047,Z5588,Z2047,Z2047⟩,⟨(R u64 Z2845 64),(R Z6612 u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩,(R Z4126 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4426,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u12 Z1425 12),Z5283,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2328 109),Z5719,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7029 u70 70),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4650 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1590 93),(R Z5384 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z5862,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,(R Z7541 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z960 u20 20),Z5092,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1846,Z5508,Z1846,Z1846⟩,⟨(R u113 Z2720 113),Z6276,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3733⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z5193 u20 20),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2159,Z5608,Z2159,Z2159⟩,⟨(R u113 Z2928 113),Z6680,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4174⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4479,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1483 29),(R Z5316 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2364 109),Z5746,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3258 u128 128),Z7220,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4691,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5411 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6010 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3563,(R Z7707 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u88 Z1033 88),Z5116,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5531,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2774,Z6440,Z2774,Z2774⟩,Z3795⟩,⟨⟨Z1310,Z5216,Z1310,Z1310⟩,⟨Z2225,Z5642,Z2225,Z2225⟩,⟨(R u124 Z2985 124),(R Z6765 u68 68),(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R Z4226 u106 106)⟩⟩,⟨⟨⟨Z459,Z4533,Z459,Z459⟩,⟨(R u29 Z1501 29),(R Z5341 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5781,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3317,Z7309,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z757 80),Z4730,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1765,Z5448,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R Z6092 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3616,Z7752,Z3616,Z3616⟩⟩,⟨⟨(R Z1117 u24 24),(R Z5141 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1971 u104 104),Z5558,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2818,Z6548,Z2818,Z2818⟩,Z3866⟩,⟨⟨Z1354,Z5241,Z1354,Z1354⟩,⟨(R u12 Z2251 12),Z5666,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z3031 124),(R Z6834 u68 68),(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R Z4276 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4351,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1402,Z5267,Z1402,Z1402⟩,⟨(R u109 Z2314 109),Z5701,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3094 124),(R Z6901 u70 70),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4575,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1554 29),(R Z5368 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R Z5842 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3434,(R Z7373 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z907 u20 20),(R Z5077 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1828,(R Z5489 u106 106),Z1828,Z1828⟩,⟨(R u124 Z2665 124),Z6220,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3691⟩,⟨⟨(R u88 Z1183 88),(R Z5176 u106 106),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2083,Z5593,Z2083,Z2083⟩,⟨Z2852,Z6634,Z2852,Z2852⟩,Z4143⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4442 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u124 Z1448 124),(R Z5296 u106 106),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2332 45),Z5724,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3183,Z7174,Z3183,Z3183⟩⟩,⟨⟨(R u12 Z574 12),(R Z4658 u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1594 93),(R Z5389 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),Z5871,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3493,Z7559,Z3493,Z3493⟩⟩,⟨⟨Z983,Z5097,Z983,Z983⟩,⟨(R Z1865 u104 104),Z5516,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2748,(R Z6370 u104 104),Z2748,Z2748⟩,Z3756⟩,⟨⟨(R u88 Z1249 88),(R Z5197 u20 20),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2189,Z5616,Z2189,Z2189⟩,⟨Z2942,Z6704,Z2942,Z2942⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4498,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1487 93),(R Z5322 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),(R Z5754 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3263,Z7248,Z3263,Z3263⟩⟩,⟨⟨Z671,Z4702,Z671,Z671⟩,⟨Z1712,Z5419,Z1712,Z1712⟩,⟨Z2575,(R Z6024 u68 68),Z2575,Z2575⟩,⟨Z3572,Z7716,Z3572,Z3572⟩⟩,⟨⟨(R u29 Z1056 29),Z5122,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1931,Z5536,Z1931,Z1931⟩,⟨Z2779,(R Z6504 u104 104),Z2779,Z2779⟩,Z3813⟩,⟨⟨Z1322,Z5221,Z1322,Z1322⟩,⟨Z2236,Z5648,Z2236,Z2236⟩,⟨Z2999,(R (R Z6771 u68 68) u104 104),Z2999,Z2999⟩,Z4238⟩⟩,⟨⟨⟨(R u12 Z474 12),Z4537,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u29 Z1505 29),(R Z5346 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 Z2443 64),Z5788,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3325,Z7323,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z807 80),Z5058,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1789,Z5454,Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R Z6148 u71 71),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3632,(R Z7770 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z1121 u24 24),Z5146,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1975 u70 70),(R Z5571 u106 106),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u103 Z2823 103),Z6564,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3875⟩,⟨⟨Z1358,Z5246,Z1358,Z1358⟩,⟨(R u12 Z2260 12),Z5671,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3035 124),(R Z6842 u68 68),(R u124 Z3035 124),(R u124 Z3035 124)⟩,(R (R Z4288 u20 20) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4367,Z35,Z35⟩,⟨Z1409,Z5272,Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z5708,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6927 u70 70),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z555,Z4599,Z555,Z555⟩,⟨(R u29 Z1564 29),(R Z5373 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R Z5848 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3454,Z7383,Z3454,Z3454⟩⟩,⟨⟨Z925,(R Z5083 u20 20),Z925,Z925⟩,⟨Z1832,Z5495,Z1832,Z1832⟩,⟨(R u124 Z2672 124),Z6252,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3712⟩,⟨⟨(R u88 Z1231 88),Z5181,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z2128 109),Z5598,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,Z6648,Z2867,Z2867⟩,Z4155⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4452,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1468 29),Z5301,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),(R Z5736 u106 106),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3207 u128 128),(R Z7180 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4670 u106 106),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5401 u20 20) u106 106),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2532 49),(R Z5968 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3503,Z7688,Z3503,Z3503⟩⟩,⟨⟨Z988,Z5103,Z988,Z988⟩,⟨(R (R Z1869 u68 68) u104 104),Z5521,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2757,Z6412,Z2757,Z2757⟩,Z3761⟩,⟨⟨(R u93 Z1281 93),(R Z5203 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,Z5623,Z2210,Z2210⟩,⟨(R Z2967 u60 60),(R (R Z6724 u68 68) u70 70),(R Z2967 u60 60),(R Z2967 u60 60)⟩,Z4203⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4514,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1491 93),(R Z5329 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),(R Z5768 u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3272 64),(R Z7257 u104 104),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4707,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1736,Z5430,Z1736,Z1736⟩,⟨(R u49 Z2579 49),(R Z6068 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3579,Z7734,Z3579,Z3579⟩⟩,⟨⟨(R u93 Z1077 93),Z5129,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z5541,Z1943,Z1943⟩,⟨Z2783,Z6514,Z2783,Z2783⟩,Z3843⟩,⟨⟨Z1330,Z5230,Z1330,Z1330⟩,⟨Z2240,Z5654,Z2240,Z2240⟩,⟨Z3019,(R (R Z6798 u68 68) u104 104),Z3019,Z3019⟩,Z4251⟩⟩,⟨⟨⟨(R (R Z507 u76 76) u106 106),Z4546,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1509 29),(R Z5351 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2474 80),(R Z5801 u106 106),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3335,Z7346,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5062,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u103 Z1808 103),Z5459,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2626,Z6190,Z2626,Z2626⟩,⟨Z3641,Z7789,Z3641,Z3641⟩⟩,⟨⟨(R u88 Z1136 88),Z5152,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),Z5576,(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,⟨(R u103 Z2830 103),Z6582,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3880⟩,⟨⟨Z1364,(R Z5251 u106 106),Z1364,Z1364⟩,⟨(R u124 Z2285 124),Z5678,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3043,(R Z6850 u68 68),Z3043,Z3043⟩,(R Z4298 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4312 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1381,Z5258,Z1381,Z1381⟩,⟨(R u45 Z2302 45),(R Z5691 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3081 124),(R (R Z6860 u68 68) u104 104),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z512,Z4555,Z512,Z512⟩,⟨(R u93 Z1532 93),(R Z5358 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2496 49),Z5809,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3353,(R Z7362 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5068,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,Z5469,Z1821,Z1821⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6204 u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3651,(R Z7810 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R Z1169 u24 24),Z5160,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2041,Z5583,Z2041,Z2041⟩,⟨Z2840,(R Z6604 u104 104),Z2840,Z2840⟩,Z3887⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4403,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1414,Z5279,Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z5715,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7011 u70 70) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z561 u76 76),Z4614,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1569 29),(R Z5380 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z5856,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,(R Z7531 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z934,Z5089,Z934,Z934⟩,⟨Z1837,Z5502,Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z6268,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3719⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z5188,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2156,Z5604,Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z6668,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4467,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1474 29),Z5308,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),Z5742,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3217 64),(R Z7207 u104 104),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4679,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5407 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6000 u68 68) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,Z7699,Z3536,Z3536⟩⟩,⟨⟨Z1024,Z5113,Z1024,Z1024⟩,⟨(R u109 Z1905 109),Z5527,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z6430,Z2770,Z2770⟩,Z3773⟩,⟨⟨Z1304,Z5210,Z1304,Z1304⟩,⟨Z2217,(R Z5637 u106 106),Z2217,Z2217⟩,⟨(R u124 Z2976 124),(R Z6758 u68 68),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4527 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),(R Z5336 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),Z5777,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3280 64),Z7273,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4718,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1761,Z5441,Z1761,Z1761⟩,⟨(R u49 Z2591 49),(R Z6082 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3613,Z7748,Z3613,Z3613⟩⟩,⟨⟨Z1101,Z5137,Z1101,Z1101⟩,⟨Z1950,(R Z5552 u106 106),Z1950,Z1950⟩,⟨Z2796,Z6536,Z2796,Z2796⟩,Z3856⟩,⟨⟨Z1349,Z5236,Z1349,Z1349⟩,⟨(R u12 Z2246 12),Z5661,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 Z3028 124),(R Z6830 u68 68),(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R Z4270 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4343 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1394,Z5263,Z1394,Z1394⟩,⟨(R u45 Z2308 45),Z5696,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3088 124),(R Z6869 u68 68),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4568,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1536 93),(R Z5364 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),Z5816,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,(R Z7370 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5073 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,Z5477,Z1825,Z1825⟩,⟨Z2660,Z6212,Z2660,Z2660⟩,⟨Z3674,Z7844,Z3674,Z3674⟩⟩,⟨⟨(R u88 Z1178 88),(R Z5172 u106 106),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5589,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2846,(R Z6616 u104 104),Z2846,Z2846⟩,Z4131⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4427,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1440,Z5284,Z1440,Z1440⟩,⟨Z2329,Z5720,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7061 u71 71),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4651 u106 106),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1591 93),(R Z5385 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z5864,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,(R Z7542 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z967,Z5093,Z967,Z967⟩,⟨Z1847,Z5510,Z1847,Z1847⟩,⟨Z2731,Z6280,Z2731,Z2731⟩,Z3735⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R Z5194 u20 20),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2160,(R Z5610 u106 106),Z2160,Z2160⟩,⟨(R u113 Z2933 113),Z6682,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4175⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4487 u106 106),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u93 Z1484 93),(R Z5317 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),Z5748,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3259 u128 128),(R Z7240 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4694,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5413 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6012 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3564,(R Z7709 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R Z1039 u68 68),Z5117,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1924,Z5532,Z1924,Z1924⟩,⟨Z2775,Z6444,Z2775,Z2775⟩,Z3797⟩,⟨⟨Z1311,Z5217,Z1311,Z1311⟩,⟨Z2230,Z5643,Z2230,Z2230⟩,⟨(R u124 Z2987 124),(R Z6766 u68 68),(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R Z4227 u106 106)⟩⟩,⟨⟨⟨(R u12 Z463 12),Z4534,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1502 29),(R Z5342 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),Z5782,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3318,(R Z7312 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z776 u71 71),Z4731,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1773,Z5449,Z1773,Z1773⟩,⟨(R u113 Z2605 113),(R Z6128 u71 71),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3618,Z7760,Z3618,Z3618⟩⟩,⟨⟨(R Z1118 u24 24),Z5142,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5566 u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u103 Z2819 103),Z6550,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3868⟩,⟨⟨Z1355,Z5242,Z1355,Z1355⟩,⟨Z2253,Z5667,Z2253,Z2253⟩,⟨(R u124 Z3032 124),(R Z6839 u68 68),(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R Z4277 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1406,Z5268,Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z5703,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3098 124),(R (R Z6909 u70 70) u104 104),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z531,Z4583,Z531,Z531⟩,⟨(R u29 Z1555 29),(R Z5369 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z5843 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3437,Z7377,Z3437,Z3437⟩⟩,⟨⟨Z920,(R Z5079 u20 20),Z920,Z920⟩,⟨Z1829,(R Z5490 u106 106),Z1829,Z1829⟩,⟨(R u124 Z2668 124),Z6224,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3707⟩,⟨⟨(R u88 Z1228 88),(R Z5177 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u45 Z2084 45),Z5594,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2854 64),Z6636,(R u64 Z2854 64),(R u64 Z2854 64)⟩,Z4146⟩⟩,⟨⟨⟨Z88,(R Z4443 u106 106),Z88,Z88⟩,⟨(R u124 Z1452 124),(R Z5297 u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2333 45),(R Z5732 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3201,Z7177,Z3201,Z3201⟩⟩,⟨⟨(R u12 Z575 12),(R Z4659 u106 106),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1595 93),(R (R Z5397 u20 20) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),(R (R Z5956 u68 68) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3498,Z7581,Z3498,Z3498⟩⟩,⟨⟨Z984,Z5098,Z984,Z984⟩,⟨(R (R Z1866 u68 68) u104 104),Z5517,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2749,(R Z6372 u104 104),Z2749,Z2749⟩,Z3758⟩,⟨⟨Z1254,(R Z5198 u20 20),Z1254,Z1254⟩,⟨Z2197,(R Z5618 u106 106),Z2197,Z2197⟩,⟨Z2946,(R (R Z6714 u68 68) u70 70),Z2946,Z2946⟩,Z4187⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z4499,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1488 93),(R Z5323 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z5755,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3266 64),(R Z7249 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4703,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1723,Z5420,Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R Z6036 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3574,Z7718,Z3574,Z3574⟩⟩,⟨⟨(R u29 Z1057 29),Z5123,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1936,Z5537,Z1936,Z1936⟩,⟨Z2780,Z6508,Z2780,Z2780⟩,Z3823⟩,⟨⟨Z1323,Z5224,Z1323,Z1323⟩,⟨Z2237,Z5649,Z2237,Z2237⟩,⟨Z3012,(R Z6772 u68 68),Z3012,Z3012⟩,Z4239⟩⟩,⟨⟨⟨(R u12 Z475 12),Z4538,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1506 29),(R Z5347 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u64 Z2447 64),(R Z5796 u106 106),(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3326,(R Z7324 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5059,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u103 Z1796 103),Z5455,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),(R Z6150 u71 71),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3633,(R Z7771 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u88 Z1125 88),Z5147,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5572,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u103 Z2827 103),(R Z6572 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3876⟩,⟨⟨Z1359,Z5247,Z1359,Z1359⟩,⟨Z2273,Z5674,Z2273,Z2273⟩,⟨Z3037,(R Z6843 u68 68),Z3037,Z3037⟩,(R Z4292 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4378,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1410,Z5273,Z1410,Z1410⟩,⟨(R u109 Z2319 109),(R Z5710 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3102 124),(R (R Z6951 u70 70) u104 104),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z556,Z4602,Z556,Z556⟩,⟨(R u29 Z1565 29),(R (R Z5375 u20 20) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R Z5849 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3455,Z7390,Z3455,Z3455⟩⟩,⟨⟨Z927,(R Z5084 u20 20),Z927,Z927⟩,⟨Z1833,Z5497,Z1833,Z1833⟩,⟨(R u124 Z2674 124),Z6256,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3713⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5182,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z2133 u106 106),Z5599,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2870 88),Z6654,(R u88 Z2870 88),(R u88 Z2870 88)⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4454,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1469 29),Z5302,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),(R Z5737 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3208 u128 128),Z7181,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4671 u106 106),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5402 u20 20) u106 106),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2549 113),(R Z5980 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,(R Z7689 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u88 Z1016 88),Z5104,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5522,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2762,Z6416,Z2762,Z2762⟩,Z3762⟩,⟨⟨(R u93 Z1286 93),(R Z5204 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,Z5624,Z2211,Z2211⟩,⟨(R Z2969 u60 60),(R Z6754 u68 68),(R Z2969 u60 60),(R Z2969 u60 60)⟩,Z4206⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z4515,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1492 93),(R Z5330 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),(R Z5770 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3273 64),(R Z7265 u104 104),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z696,Z4708,Z696,Z696⟩,⟨Z1750,Z5432,Z1750,Z1750⟩,⟨(R u49 Z2587 49),(R (R Z6072 u70 70) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3589,Z7735,Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1082 93),Z5132,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,(R Z5544 u106 106),Z1945,Z1945⟩,⟨Z2784,Z6516,Z2784,Z2784⟩,Z3847⟩,⟨⟨Z1336,Z5231,Z1336,Z1336⟩,⟨Z2241,(R Z5656 u106 106),Z2241,Z2241⟩,⟨(R Z3020 u60 60),(R Z6801 u68 68),(R Z3020 u60 60),(R Z3020 u60 60)⟩,(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R (R Z508 u76 76) u106 106),Z4547,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1510 29),(R Z5352 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5803,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3337,Z7348,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z819 80),Z5063,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1815,Z5460,Z1815,Z1815⟩,⟨Z2628,Z6192,Z2628,Z2628⟩,⟨Z3642,(R Z7797 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R Z1146 u70 70),Z5153,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),Z5577,(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,⟨Z2831,Z6584,Z2831,Z2831⟩,Z3881⟩,⟨⟨Z1368,Z5252,Z1368,Z1368⟩,⟨(R (R Z2290 u76 76) u106 106),Z5679,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3044,(R Z6851 u68 68),Z3044,Z3044⟩,(R Z4300 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28543 ok28543)
