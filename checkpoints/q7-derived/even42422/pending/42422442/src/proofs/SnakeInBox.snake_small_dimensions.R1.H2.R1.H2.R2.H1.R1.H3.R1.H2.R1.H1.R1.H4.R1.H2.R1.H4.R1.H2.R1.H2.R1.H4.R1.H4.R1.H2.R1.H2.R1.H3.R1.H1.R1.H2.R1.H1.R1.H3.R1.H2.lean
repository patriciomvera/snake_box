import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s22019 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211625) (lf 286725) (lf 286725)) (node (lf 11745452175) (lf 900818886352863272) (lf 11745452175) (lf 11745452175)) (node (lf 1062970472097464516) (lf 7305649321597894688782) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104127393965)) (node (node (lf 1138699) (lf 13422362640) (lf 1138699) (lf 1138699)) (node (lf 105015642742935) (lf 8855337974269622157364) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 118760409858116) (lf 122610110881943) (lf 122610110881943)) (lf 136905641074869)) (node (node (lf 954862087519248516) (lf 131951865233436) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16980091061) (lf 1130494775062216712) (lf 16980091061) (lf 16980091061)) (lf 16980353229) (lf 136904835801273)) (node (node (lf 125906229436549) (lf 117660629778496) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 1130522267014070342) (lf 127008023060679) (lf 127008023060679)) (lf 6912794663) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 16107700398) (lf 1080973869248479272) (lf 16107700398) (lf 16107700398)) (node (lf 794641) (lf 9002839851673342902292) (lf 794641) (lf 794641)) (lf 132507192058031)) (node (node (lf 112710479093899) (lf 6442778640) (lf 112710479093899) (lf 112710479093899)) (node (lf 66524816023605) (lf 7896107283534492270646) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287348821) (lf 130857722298476) (lf 53332287348821) (lf 53332287348821)) (lf 69827109511223)) (node (node (lf 963870386419851410) (lf 12214255656) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953575583) (lf 1130511268005314572) (lf 12953575583) (lf 12953575583)) (lf 17114587295) (lf 14020088513050675216444)) (node (node (lf 819750800901554310) (lf 14227865684) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745223) (lf 16846225512) (lf 57730333745223) (lf 57730333745223)) (lf 66528037642281) (lf 3506479))) (node (node (node (lf 13221798021) (lf 1335392) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 136347495694376) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 8781532974780047196196) (lf 14430134419) (lf 14430134419)) (lf 16175177961)) (node (node (lf 783713206178758790) (lf 1080963973643681808) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516139) (lf 9371846814931498893376) (lf 516139) (lf 516139)) (lf 119311374647496) (lf 135805995245751)) (node (node (lf 12684861581) (lf 112161729380396) (lf 12684861581) (lf 12684861581)) (node (lf 1581245) (lf 1130538755930636302) (lf 1581245) (lf 1581245)) (lf 1990819) (lf 1148555360443547838)) (node (node (lf 3154485291) (lf 139654889193596) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 90169080578056) (lf 128107668906183) (lf 128107668906183)) (lf 1117024664621449416) (lf 3522881))) (node (node (node (lf 13355835527) (lf 900825483422752832) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759972) (lf 1080958476085887020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 108862791794726) (lf 121510330671253) (lf 121510330671253)) (lf 112434676557187077582389332)) (node (node (lf 14161207443) (lf 131948912312336) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 8855392030659290234956) (lf 4362575925) (lf 4362575925)) (lf 1728715) (lf 66528440295481)) (node (node (lf 1294492) (lf 105565196386356) (lf 1294492) (lf 1294492)) (node (lf 97926681115941660810297348) (lf 1130522266074546232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443613413) (lf 3244301)) (node (node (lf 95119232770189) (lf 1116978477548699676) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 130851011411976) (lf 15772246155) (lf 15772246155)) (lf 110016382146554406048989228) (lf 3211609)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 900819985864507432) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 90169483231246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368015970476)) (node (node (lf 13624254603) (lf 786448) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 8855355988668131672116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 134153572876356) (lf 135804116164807) (lf 135804116164807)) (lf 134705544077493)) (node (node (lf 47832447049751) (lf 10603528222) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 1130522262853320712) (lf 1564735) (lf 1564735)) (lf 6510338135) (lf 9187586568371679461560)) (node (node (lf 1026919682161262724) (lf 138551351017536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 963880284776317062) (lf 16845946950) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638257831) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 12282405043) (lf 954875276826345512) (lf 12282405043) (lf 12282405043)) (node (lf 6510190609) (lf 9002839852772854530070) (lf 6510190609) (lf 6510190609)) (lf 1144046262788374758)) (node (node (lf 112711552966797) (lf 1135001672419213328) (lf 112711552966797) (lf 112711552966797)) (node (lf 11511308769138242404392) (lf 9371846809433940754486) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 66526963769431) (lf 135256305746036) (lf 66526963769431) (lf 66526963769431)) (lf 113038991888536552793096246)) (node (node (lf 237595) (lf 14227767336) (lf 237595) (lf 237595)) (node (lf 17114325175) (lf 1130531059214909452) (lf 17114325175) (lf 17114325175)) (lf 942187) (lf 1139548161054703836)) (node (node (lf 8486322024707295297670) (lf 139652204838996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 1130537662861443182) (lf 7047028805) (lf 7047028805)) (lf 108807751488355205487591464) (lf 3473719))) (node (node (node (lf 2617319431) (lf 94560953106467) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740197) (lf 783720899605282860) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 108862657576996) (lf 64327403610181) (lf 64327403610181)) (lf 16443662515)) (node (node (lf 95668115988614) (lf 1135012667535654928) (lf 95668115988614) (lf 95668115988614)) (node (lf 1548467) (lf 1116998268757999680) (lf 1548467) (lf 1548467)) (lf 136354006204616) (lf 135805189939383)) (node (node (lf 1302559) (lf 136350985551916) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 1130533258775068692) (lf 680003) (lf 680003)) (lf 7852597349) (lf 3187075)) (node (node (lf 11745452171) (lf 783712103512260636) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 9002839845076273135624) (lf 119310502109321) (lf 119310502109321)) (lf 16040943819) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 1144024264971190339) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424645268) (lf 918829987938271278) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 107764488110136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 112434676557187076642734132)) (node (node (lf 99516339626131) (lf 1135043453861691408) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074925) (lf 1135023662652194900) (lf 4094074925) (lf 4094074925)) (lf 1810525) (lf 66528305946681)) (node (node (lf 319523) (lf 131953475846196) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 1130537659237564472) (lf 112713432342661) (lf 112713432342661)) (lf 16443547813) (lf 3277079)) (node (node (lf 12684992653) (lf 6715398556030482104350) (lf 12684992653) (lf 12684992653)) (node (lf 6241755205) (lf 8707601870102859120652) (lf 6241755205) (lf 6241755205)) (lf 132507057873069) (lf 3539291)))) (node (node (node (node (lf 1597575) (lf 3228021) (lf 1597575) (lf 1597575)) (node (lf 8781505959233624260750) (lf 1116992771199516712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 581647) (lf 101164599672846) (lf 581647) (lf 581647)) (lf 69826572574823)) (node (node (lf 7453250302387237781643) (lf 17046683664) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515577) (lf 8855401024664405458996) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 129755660517446) (lf 135804116066455) (lf 135804116066455)) (lf 9150688575524852891828)) (node (node (lf 118208171532435) (lf 116558836432926) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523358271) (lf 1130537656016338952) (lf 8523358271) (lf 8523358271)) (lf 778327) (lf 1024123)) (node (node (lf 56628540153895) (lf 13422559304) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 1098997064119549979) (lf 1646665) (lf 1646665)) (lf 16577781959) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 1117004865827602472) (lf 16308953267) (lf 16308953267)) (node (lf 7583899665) (lf 6789149506826970382372) (lf 7583899665) (lf 7583899665)) (lf 1144045712696983726)) (node (node (lf 7527046286980775231620) (lf 1116988373152940048) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 136902151184567) (lf 1080963973644025910) (lf 136902151184567) (lf 136902151184567)) (lf 66526963769417) (lf 140204444672231)) (node (node (lf 1269907) (lf 16643981352) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 1130538755796418572) (lf 1581121) (lf 1581121)) (lf 1892581) (lf 9335178535360133824700)) (node (node (lf 31338833174537) (lf 138552827412566) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 16846323828) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803301) (lf 3359035))) (node (node (node (lf 4764917767) (lf 112163272884264) (lf 4764917767) (lf 4764917767)) (node (lf 134702322573461) (lf 864785692898099244) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 127554355527716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007157)) (node (node (lf 1140957193) (lf 1080973869248479248) (lf 1140957193) (lf 1140957193)) (node (lf 1564851) (lf 8855392028460266979400) (lf 1564851) (lf 1564851)) (lf 1827037) (lf 9150697582724241866934)) (node (node (lf 12819095703) (lf 100067235512366) (lf 12819095703) (lf 12819095703)) (node (lf 1728707) (lf 16845553686) (lf 1728707) (lf 1728707)) (lf 7315693637) (lf 3449251)) (node (node (lf 59926403964965) (lf 7822284264148849655836) (lf 59926403964965) (lf 59926403964965)) (node (lf 972888033719779464) (lf 107761266884616) (lf 972888033719779464) (lf 972888033719779464)) (lf 68727060930667) (lf 3162439))) (node (node (node (lf 9740205138888510980100) (lf 10469212176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 65424767508503) (lf 9150404814656219037748) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 118759604551736) (lf 1761367) (lf 1761367)) (lf 139104664576213)) (node (node (lf 117108525670533) (lf 95667980976156) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107757) (lf 1135039055815114848) (lf 8389107757) (lf 8389107757)) (lf 8389369941) (lf 136905775554777)) (node (node (lf 1466531) (lf 116560447045686) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 1130512371275055172) (lf 117111747289221) (lf 117111747289221)) (lf 7449944167) (lf 3473693)) (node (node (lf 1433647) (lf 9371846796239801221150) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 118756651761676) (lf 59928551661581) (lf 59928551661581)) (lf 132507057823949) (lf 3440993)))) (node (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174817453) (lf 918844280247222312) (lf 16174817453) (lf 16174817453)) (node (lf 630801) (lf 6789140490831622602772) (lf 630801) (lf 630801)) (lf 8523735087)) (node (node (lf 42334217707533) (lf 105557411561488) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737953558569) (lf 1135006070466150452) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076770979996205891734) (lf 134154915053656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 69827109511283)) (node (node (lf 118209782210711) (lf 139648580960286) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243487) (lf 1130484879725854732) (lf 4228243487) (lf 4228243487)) (lf 778271) (lf 2056435)) (node (node (lf 100617059360903) (lf 139651399532616) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 1130533264412213352) (lf 40136939708425) (lf 40136939708425)) (lf 1908841) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412517) (lf 117654187327528) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 7969822192339821985828) (lf 14430150867) (lf 14430150867)) (lf 7584211049)) (node (node (lf 3154255887) (lf 1135006070465789968) (lf 3154255887) (lf 3154255887)) (node (lf 136351858475188) (lf 7822320312737077985344) (lf 136351858475188) (lf 136351858475188)) (lf 119311441764553) (lf 136905775440055)) (node (node (lf 10478164998020038606860) (lf 98967589650476) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 175926223028284) (lf 1130531059349127182) (lf 175926223028284) (lf 175926223028284)) (lf 1876131) (lf 14093884496544902398014)) (node (node (lf 57728185999397) (lf 17046683744) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745161) (lf 8559928836122088685576) (lf 57730333745161) (lf 57730333745161)) (lf 1117024664621465828) (lf 3375425))) (node (node (node (lf 11208302727) (lf 900818892459933748) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025317) (lf 9371846803936382615596) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237781) (lf 134151425392676) (lf 121510599237781) (lf 121510599237781)) (lf 68727597867093)) (node (node (lf 10134659219) (lf 1144026463994478608) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 9298276015816687157320) (lf 2056371) (lf 2056371)) (lf 1827027) (lf 66528440393833)) (node (node (lf 14966841503) (lf 11677728814) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128261) (lf 1130533259983028262) (lf 46734412128261) (lf 46734412128261)) (lf 15906709733) (lf 3211529)) (node (node (lf 11068532865973856059404) (lf 8855392004271011168284) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044953874296242312) (lf 8560262102494514708488) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 68727060930605) (lf 3342663))) (node (node (node (lf 109960357789828) (lf 11677319184) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669479) (lf 8855301945472603127860) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 134152767569976) (lf 65426781003799) (lf 65426781003799)) (lf 139104933028053)) (node (node (lf 954848892909928580) (lf 109961632350236) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559197) (lf 2056219) (lf 12953559197) (lf 12953559197)) (lf 8389369885) (lf 136905775325369)) (node (node (lf 88255274378863047984037892) (lf 138550679928886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 1130534361507938372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449927751) (lf 3408159)) (node (node (lf 11142328842320922066958) (lf 900814488306286632) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306960629957) (lf 82472901722126) (lf 130306960629957) (lf 130306960629957)) (lf 132507057627309) (lf 3162467))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452267) (lf 954862082686615592) (lf 16040452267) (lf 16040452267)) (node (lf 990904631520952460) (lf 7969732108252646506510) (lf 990904631520952460) (lf 990904631520952460)) (lf 9298240007368016167116)) (node (node (lf 2885804043) (lf 13690830864) (lf 2885804043) (lf 2885804043)) (node (lf 135801968320663) (lf 9150485879449511854132) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 127556503011396) (lf 135804250415303) (lf 135804250415303)) (lf 139104664461525)) (node (node (lf 1237015) (lf 136349911810076) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 1130504670667014152) (lf 12684992669) (lf 12684992669)) (lf 14832738461) (lf 1121531563521933528)) (node (node (lf 810742502000967812) (lf 12885688384) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118210990497927) (lf 1130531063107223622) (lf 118210990497927) (lf 118210990497927)) (lf 16040927463) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 16107700396) (lf 1117002666804314152) (lf 16107700396) (lf 16107700396)) (node (lf 925713) (lf 101165002326036) (lf 925713) (lf 925713)) (lf 140203907735727)) (node (node (lf 112711552835723) (lf 131948911853584) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524279119913) (lf 8855337975369133785142) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106603593) (lf 134156257230956) (lf 48934106603593) (lf 48934106603593)) (lf 66528440148023)) (node (node (lf 963870385950048390) (lf 12885426216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114341567) (lf 1130512367516958732) (lf 17114341567) (lf 17114341567)) (lf 1585320401457348696) (lf 14020088513050138345532)) (node (node (lf 1035927981531652258) (lf 131955623329876) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166964745) (lf 1130534364192292972) (lf 48933166964745) (lf 48933166964745)) (lf 108807751488355205487820872) (lf 3391797))) (node (node (node (lf 7231862348606289805445) (lf 1597536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93089501971846011145191444) (lf 139646433230888) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 107763145932836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 132507124990184)) (node (node (lf 86871016292486) (lf 1116992771199516688) (lf 86871016292486) (lf 86871016292486)) (node (lf 417835) (lf 8855355995265201438784) (lf 417835) (lf 417835)) (lf 136354006221012) (lf 140204310323415)) (node (node (lf 14832345229) (lf 116559775957036) (lf 14832345229) (lf 14832345229)) (node (lf 1581241) (lf 9529679886) (lf 1581241) (lf 1581241)) (lf 8929278100447367282850) (lf 1148555359906676926)) (node (node (lf 11745468587) (lf 85768349745180) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 6789149491433807593480) (lf 119310502125705) (lf 119310502125705)) (lf 7449976939) (lf 3547567))) (node (node (node (lf 11208417415) (lf 963880277192015907) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759956) (lf 1135001672419639340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 118758396592166) (lf 134704470204565) (lf 134704470204565)) (lf 112434676557187077582389300)) (node (node (lf 7748434236364146507923) (lf 138546787385360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 1117004865827766348) (lf 4362575917) (lf 4362575917)) (lf 2056403) (lf 66528440164409)) (node (node (lf 1573022) (lf 109963242962996) (lf 1573022) (lf 1573022)) (node (lf 97926681115943859833552900) (lf 1130531062167699512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676933) (lf 3375377)) (node (node (lf 12684992677) (lf 1144000075715575836) (lf 12684992677) (lf 12684992677)) (node (lf 1053954476615417994) (lf 134149546344456) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 110016824868412175078228012) (lf 3277145)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 16040452239) (lf 963870381587218472) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472097415308) (lf 6789149494732342476814) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 9298226494919463764140)) (node (node (lf 11476787339) (lf 16107044880) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 954862083492184116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 8560262136579375169606) (lf 118211661586583) (lf 118211661586583)) (lf 9298276040563618513108)) (node (node (lf 10256777031044682629126) (lf 94568603549726) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592311) (lf 1130531058946473992) (lf 4362592311) (lf 4362592311)) (lf 794719) (lf 1121531562716496056)) (node (node (lf 8412526040113556504708) (lf 139650862661696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 1130531064315183192) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577847527) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 963882476215304232) (lf 12148170899) (lf 12148170899)) (node (lf 7583932433) (lf 101165136543766) (lf 7583932433) (lf 7583932433)) (lf 1080995317913796782)) (node (node (lf 774704907278172292) (lf 810743593928343568) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11511308769138242388008) (lf 8855392018564662329398) (lf 11511308769138242388008) (lf 11511308769138242388008)) (lf 66526426882121) (lf 140204444672243)) (node (node (lf 253979) (lf 14362001448) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 1130533258238197772) (lf 12819226783) (lf 12819226783)) (lf 876611) (lf 1139548161054703804)) (node (node (lf 31338833174565) (lf 14362083414) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899512329) (lf 1130538762373087342) (lf 4899512329) (lf 4899512329)) (lf 136905372803303) (lf 3178809))) (node (node (node (lf 4764803079) (lf 109962102112296) (lf 4764803079) (lf 4764803079)) (node (lf 101716973740181) (lf 7379508371979579588652) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 8781623046772594769956) (lf 48933972254741) (lf 48933972254741)) (lf 16577880275)) (node (node (lf 9346855575561) (lf 1144019866924613648) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548459) (lf 1144019866924875840) (lf 1548459) (lf 1548459)) (lf 761883) (lf 9372063017957968363734)) (node (node (lf 10551960982613777399830) (lf 138550008840236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 1130534358286712852) (lf 1614019) (lf 1614019)) (lf 7047258181) (lf 3318163)) (node (node (lf 15772016811) (lf 7822239228152575868956) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 101164197019656) (lf 128106595131529) (lf 128106595131529)) (lf 16040943787) (lf 3260741))) (node (node (node (lf 1122313) (lf 112163273048140) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 1135002771931267118) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 9002902921859335503928) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104933028083)) (node (node (lf 117108525670547) (lf 1144050653250650128) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074909) (lf 1117010363385905238) (lf 4094074909) (lf 4094074909)) (lf 6510321749) (lf 66527500640313)) (node (node (lf 1351843) (lf 136351522422836) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 1130538758749208632) (lf 125908377215173) (lf 125908377215173)) (lf 15369543845) (lf 3375389)) (node (node (lf 15906218125) (lf 783713203023888414) (lf 15906218125) (lf 15906218125)) (node (lf 7315497029) (lf 9076626823570268815372) (lf 7315497029) (lf 7315497029)) (lf 139104127639725) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 12953444525) (lf 900825483422728232) (lf 12953444525) (lf 12953444525)) (node (lf 909327) (lf 107761669537806) (lf 909327) (lf 909327)) (lf 8523751535)) (node (node (lf 1155085) (lf 954848888546885648) (lf 1155085) (lf 1155085)) (node (lf 35737953558581) (lf 9298122882434240004148) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571270) (lf 127557845188696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9298262528114529304756)) (node (node (lf 118209782145171) (lf 10603986974) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 1130538755527983112) (lf 4228309039) (lf 4228309039)) (lf 8523604055) (lf 1040507)) (node (node (lf 88859811084653856798556166) (lf 131954818023496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 1130537661385048152) (lf 4899528773) (lf 4899528773)) (lf 16577781927) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 16308920467) (lf 1135019264605519912) (lf 16308920467) (lf 16308920467)) (node (lf 7584096273) (lf 91270471270436) (lf 7584096273) (lf 7584096273)) (lf 1974385)) (node (node (lf 918828892453707908) (lf 864790088797028368) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 136902151184565) (lf 1116992771199860790) (lf 136902151184565) (lf 136902151184565)) (lf 12691900403601495457864) (lf 140204444672215)) (node (node (lf 1269899) (lf 16912449576) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 16845471756) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925349) (lf 2089087)) (node (node (lf 57728185999399) (lf 16107044960) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047159881) (lf 16846340214) (lf 7047159881) (lf 7047159881)) (lf 132506789388489) (lf 3391803))) (node (node (node (lf 4765048839) (lf 116561319460904) (lf 4765048839) (lf 4765048839)) (node (lf 103916265447589) (lf 8855301941074556616748) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 129753378816036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727597867123)) (node (node (lf 1224988445433233416) (lf 1080976068271767568) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564843) (lf 9371900862525073948744) (lf 1564843) (lf 1564843)) (lf 1810643) (lf 9372063017957162926262)) (node (node (lf 14966579351) (lf 109962840309806) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 16845668388) (lf 1613893) (lf 1613893)) (lf 7852564549) (lf 3514795)) (node (node (lf 59926403915789) (lf 8855337961075482624028) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 7969885227341442498568) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 68726792478797) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 10603446288) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65424633159703) (lf 9297978767246163886132) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 127555697705016) (lf 65426915254343) (lf 65426915254343)) (lf 139104664576181)) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107741) (lf 1135043453861691488) (lf 8389107741) (lf 8389107741)) (lf 6241820701) (lf 136905775554745)) (node (node (lf 1351717) (lf 12214599734) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1130522266879852612) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7986815079) (lf 3490077)) (node (node (lf 61026049777679) (lf 918821191845249054) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 6051198666989325418510) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823917) (lf 3490145)))) (node (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 12886327468) (lf 954873077803057192) (lf 12886327468) (lf 12886327468)) (node (lf 794697) (lf 8707601874500905631764) (lf 794697) (lf 794697)) (lf 140203907735787)) (node (node (lf 42334217805837) (lf 109955994943504) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023607) (lf 9298239976024551850036) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061472918) (lf 135254426697816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 66528440377431)) (node (node (lf 118209782145159) (lf 11543085096) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341871) (lf 1130485979237498892) (lf 8523341871) (lf 8523341871)) (lf 8523603999) (lf 2056427)) (node (node (lf 127005875364007) (lf 13690994764) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286983) (lf 1130534363923857512) (lf 5973286983) (lf 5973286983)) (lf 62129454227529) (lf 3457325))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 31339638464533) (lf 1117010363385823272) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 9002839860469435924516) (lf 16309199059) (lf 16309199059)) (lf 7584194665)) (node (node (lf 3154370575) (lf 864791188308672528) (lf 3154370575) (lf 3154370575)) (node (lf 136352328261814) (lf 8855337980866691924032) (lf 136352328261814) (lf 136352328261814)) (lf 136903762043093) (lf 136905775308983)) (node (node (lf 10537312397) (lf 100067101294636) (lf 10537312397) (lf 10537312397)) (node (lf 175926223028280) (lf 1130533258372415502) (lf 175926223028280) (lf 175926223028280)) (lf 1925351) (lf 14093884496544365527102)) (node (node (lf 57727112224777) (lf 138554572243056) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 82472499068936) (lf 119310502125765) (lf 119310502125765)) (lf 1080992019110461640) (lf 3408193))) (node (node (node (lf 13355786375) (lf 1116991674574110772) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025301) (lf 8855355984270085161004) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 9002839861568947552294) (lf 134704738771141) (lf 134704738771141)) (lf 68727597867061)) (node (node (lf 12013707411) (lf 1117009263874179088) (lf 12013707411) (lf 12013707411)) (node (lf 2056363) (lf 9372062992111659581512) (lf 2056363) (lf 2056363)) (lf 1827019) (lf 66528440393817)) (node (node (lf 8191210140077751713934) (lf 131953073193006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943860034904130) (lf 1130534359494672422) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16443580645) (lf 3260681)) (node (node (lf 11611234469) (lf 9298113862040845713436) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 118756383326216) (lf 1663051) (lf 1663051)) (lf 62129722466349) (lf 3162451))) (node (node (node (lf 109960357789828) (lf 12080021520) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669463) (lf 7527172400960118521908) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 135252279214136) (lf 65426780905495) (lf 65426780905495)) (lf 139104933028021)) (node (node (lf 954862087519248530) (lf 116558702215196) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980123837) (lf 1130480481410842632) (lf 16980123837) (lf 16980123837)) (lf 14832804045) (lf 136905641238745)) (node (node (lf 88255274414891845003001860) (lf 139650191573046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1130537660042870852) (lf 1630279) (lf 1630279)) (lf 7449927719) (lf 3473695)) (node (node (lf 11142328850567594852366) (lf 918828887084204072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793800333) (lf 6125057700878335901710) (lf 121509793800333) (lf 121509793800333)) (lf 139104127590605) (lf 3195235))))) (node (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 12819226791) (lf 98962489376808) (lf 12819226791) (lf 12819226791)) (node (lf 1062962225558880396) (lf 8560027918612425900046) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9298240007368016167084)) (node (node (lf 9597722763) (lf 14227767312) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 9298059832039456702516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 129755526299716) (lf 119311441649815) (lf 119311441649815)) (lf 139104664461493)) (node (node (lf 47830836371475) (lf 138548935098396) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091053) (lf 1130511267736879112) (lf 16980091053) (lf 16980091053)) (lf 16980353181) (lf 1121531563521933496)) (node (node (lf 1026919682631049378) (lf 131954281152576) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044231) (lf 1130533262130511942) (lf 127008023044231) (lf 127008023044231)) (lf 16577798375) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 1135017065582231592) (lf 1466419) (lf 1466419)) (node (lf 6510190665) (lf 7969876226739257507860) (lf 6510190665) (lf 6510190665)) (lf 140203773485231)) (node (node (lf 95118293049477) (lf 138546786926608) (lf 95118293049477) (lf 95118293049477)) (node (lf 66524816023593) (lf 9150485880549023481910) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426882133) (lf 135255768875116) (lf 66526426882133) (lf 66526426882133)) (lf 69826975260727)) (node (node (lf 963870386419851398) (lf 13422362664) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292335) (lf 972862741059141644) (lf 12819292335) (lf 12819292335)) (lf 942181) (lf 114852565098911132447113276)) (node (node (lf 1035923583015338118) (lf 136353669906516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 1130537662727225452) (lf 57729259986953) (lf 57729259986953)) (lf 108807456308923179341512744) (lf 3424565))) (node (node (node (lf 1105927) (lf 107212853477404) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337380) (lf 1117024657037197352) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 7969885242734605287460) (lf 1744981) (lf 1744981)) (lf 7986913395)) (node (node (lf 95667109314694) (lf 918839882200645648) (lf 95667109314694) (lf 95667109314694)) (node (lf 94905178124558540946620442) (lf 8855392024062220468288) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1117012018962530504) (lf 140204310323383)) (node (node (lf 103914386137229) (lf 11543511084) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 9530466318) (lf 565315) (lf 565315)) (lf 1876069) (lf 9408965512754617893054)) (node (node (lf 11611234443) (lf 1080949679992406044) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 8560036922513145774088) (lf 128106595147913) (lf 128106595147913)) (lf 16040960235) (lf 3178821))) (node (node (node (lf 13355901063) (lf 963880277192015939) (lf 13355901063) (lf 13355901063)) (node (lf 9002839869819446395028) (lf 1144008871808598060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 127554489745446) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 112434676557187077582258228)) (node (node (lf 1220629) (lf 1117024657037197328) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 9150666036628746534988) (lf 4362575901) (lf 4362575901)) (lf 2056395) (lf 66528306077785)) (node (node (lf 1573020) (lf 112162266251316) (lf 1573020) (lf 1573020)) (node (lf 117111747322053) (lf 1130533261190987832) (lf 117111747322053) (lf 117111747322053)) (lf 15906676901) (lf 3408145)) (node (node (lf 11611185293) (lf 900806791724859422) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 6051171644292049518604) (lf 1679437) (lf 1679437)) (lf 139104396091627) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 100062001020968) (lf 131403384971407) (lf 131403384971407)) (node (lf 909387) (lf 91268994875406) (lf 909387) (lf 909387)) (lf 9298240007367613317292)) (node (node (lf 13624270987) (lf 16643981328) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 8855392017465150701620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 118760544075846) (lf 135804653068487) (lf 135804653068487)) (lf 9298276040563618513076)) (node (node (lf 10256777044238822162438) (lf 95668115193886) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 1130533257969762312) (lf 4362592303) (lf 4362592303)) (lf 8523620447) (lf 1121530463204868280)) (node (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1130533263338471512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911047) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 16308936883) (lf 112156629106728) (lf 16308936883) (lf 16308936883)) (node (lf 7584096329) (lf 107762206408726) (lf 7584096329) (lf 7584096329)) (lf 1144046262788374702)) (node (node (lf 918828891447050372) (lf 819750793317302288) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115288719541) (lf 963870382258569270) (lf 106115288719541) (lf 106115288719541)) (lf 53332287332425) (lf 136905775538391)) (node (node (lf 1286299) (lf 786472) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 1130534357749841932) (lf 17114325167) (lf 17114325167)) (lf 942147) (lf 1139548161054572732)) (node (node (lf 22542605918217) (lf 131955757547606) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 16846274670) (lf 57730333745221) (lf 57730333745221)) (lf 132506789404873) (lf 3211577))) (node (node (node (lf 4764852231) (lf 109964249595944) (lf 4764852231) (lf 4764852231)) (node (lf 99517816152213) (lf 810742497369554988) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610133) (lf 118758262374436) (lf 64327403610133) (lf 64327403610133)) (lf 16577880243)) (node (node (lf 1140973581) (lf 918844280247222288) (lf 1140973581) (lf 1140973581)) (node (lf 1548443) (lf 8855355999663247949896) (lf 1548443) (lf 1548443)) (lf 778323) (lf 9372063017957968363702)) (node (node (lf 10551960982613777399822) (lf 139649520484396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 16845537300) (lf 1630403) (lf 1630403)) (lf 7047258149) (lf 3350935)) (node (node (lf 8633859947400709554314) (lf 819740900531290140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 7969876220142187741192) (lf 128107668906121) (lf 128107668906121)) (lf 9224444023324234301610) (lf 3293509))) (node (node (node (lf 40134926016521) (lf 1080976073842098252) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339772698647) (lf 7379517383576880857140) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 108863999754296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905641320661)) (node (node (lf 117110136283283) (lf 10469310492) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107765) (lf 1144031961552781398) (lf 8389107765) (lf 8389107765)) (lf 8389402717) (lf 13872496542763149099064)) (node (node (lf 1368227) (lf 105565330604086) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 12349300792) (lf 117111478853765) (lf 117111478853765)) (lf 9003074085041038983332) (lf 3391773)) (node (node (lf 130303739076749) (lf 819742000042917918) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167947789) (lf 101164465455116) (lf 5167947789) (lf 5167947789)) (lf 130307900154029) (lf 3375457)))) (node (node (node (node (lf 1597579) (lf 3309941) (lf 1597579) (lf 1597579)) (node (lf 16174669997) (lf 105559559241768) (lf 16174669997) (lf 16174669997)) (node (lf 7449665551) (lf 118756785979406) (lf 7449665551) (lf 7449665551)) (lf 69826572574767)) (node (node (lf 24740957921293) (lf 1080950779503951888) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772813353) (lf 1080962874132398132) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191327264458147414166) (lf 129756868477016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9298276040562678857908)) (node (node (lf 100615985488007) (lf 136350046027806) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309023) (lf 16845438984) (lf 4228309023) (lf 4228309023)) (lf 6376054815) (lf 2072827)) (node (node (lf 88859811120682653817520134) (lf 136352864600136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 1130538760896692312) (lf 48933166964805) (lf 48933166964805)) (lf 15503777959) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 1144026463994478632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 7231952429390097743908) (lf 5839167571) (lf 5839167571)) (lf 62129856946281)) (node (node (lf 25840603766799) (lf 954862082686615568) (lf 25840603766799) (lf 25840603766799)) (node (lf 105565532897460) (lf 1144014369366736950) (lf 105565532897460) (lf 105565532897460)) (lf 12691900407449987498056) (lf 140204444672183)) (node (node (lf 1286173) (lf 17046683688) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702584) (lf 1130494775464869902) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990885) (lf 69826975227999)) (node (node (lf 57727112241161) (lf 16643981408) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973286921) (lf 6051171642093026263048) (lf 5973286921) (lf 5973286921)) (lf 136904835899593) (lf 3506491))) (node (node (node (lf 9597689991) (lf 13087014952) (lf 9597689991) (lf 9597689991)) (node (lf 103916265447573) (lf 7527172396562072010796) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 9076870031144286797860) (lf 119311307530389) (lf 119311307530389)) (lf 68727329415253)) (node (node (lf 1543675923) (lf 1117004865827602448) (lf 1543675923) (lf 1543675923)) (node (lf 2056383) (lf 8855401035659521736776) (lf 2056383) (lf 2056383)) (lf 1810635) (lf 9372058511608756486326)) (node (node (lf 12819095695) (lf 112161863598126) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 1130511269750145062) (lf 46734412161093) (lf 46734412161093)) (lf 7852564517) (lf 3547567)) (node (node (lf 11068316684945203691532) (lf 918820092333621276) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262138234951729288) (lf 8560181037701221892104) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68726792478765) (lf 3260743))) (node (node (node (lf 9740205152082650513412) (lf 327696) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93696104730989123407855654) (lf 7379562419573154644020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 129754720993336) (lf 48934106488855) (lf 48934106488855)) (lf 134706483601589)) (node (node (lf 117110136283269) (lf 100066027552796) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559221) (lf 1144050653250650208) (lf 12953559221) (lf 12953559221)) (lf 8389369933) (lf 136905775456473)) (node (node (lf 29140078370853) (lf 131953610063926) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 1130531062973005892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047274567) (lf 3522845)) (node (node (lf 11142112669538808283150) (lf 1134993975838244894) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 112713566560397) (lf 6051207674188580175886) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091597) (lf 3514795)))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 16107552940) (lf 963880277192015912) (lf 16107552940) (lf 16107552940)) (node (lf 598033) (lf 8781388850795878055956) (lf 598033) (lf 598033)) (lf 132507192090799)) (node (node (lf 80999653353768227677749252) (lf 112155286634512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 66524279136297) (lf 7379562420672666271798) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 134155988795496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528440377399)) (node (node (lf 819742003734659206) (lf 11677319208) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341855) (lf 1130494775330652172) (lf 8523341855) (lf 8523341855)) (lf 17114587351) (lf 2072701)) (node (node (lf 127005338427527) (lf 131955086458956) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047028807) (lf 1130537662458789992) (lf 7047028807) (lf 7047028807)) (lf 66527500738633) (lf 3359023))) (node (node (node (lf 11074183301) (lf 1335312) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864357) (lf 1144031961552699432) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 101166076067876) (lf 14295916691) (lf 14295916691)) (lf 16175194349)) (node (node (lf 96217938911371) (lf 918834384642424848) (lf 96217938911371) (lf 96217938911371)) (node (lf 136352328261812) (lf 9150485886046581620800) (lf 136352328261812) (lf 136352328261812)) (lf 136903762043081) (lf 140204310421719)) (node (node (lf 12684861589) (lf 105564659515436) (lf 12684861589) (lf 12684861589)) (node (lf 175926223011896) (lf 1130534357884059662) (lf 175926223011896) (lf 175926223011896)) (lf 1990887) (lf 115457101795695841518534718)) (node (node (lf 57728185999369) (lf 139654083887216) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 6125057697579801018376) (lf 128106595147973) (lf 128106595147973)) (lf 1117020816129425608) (lf 3473729))) (node (node (node (lf 10134610055) (lf 900819991971561526) (lf 10134610055) (lf 10134610055)) (node (lf 134702322458773) (lf 8855392013067104190508) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 101166210285606) (lf 119311307415701) (lf 119311307415701)) (lf 66528305913909)) (node (node (lf 14161191059) (lf 1135023662652096528) (lf 14161191059) (lf 14161191059)) (node (lf 2056347) (lf 9372081006510169096264) (lf 2056347) (lf 2056347)) (lf 2056415) (lf 66528440393785)) (node (node (lf 12953313437) (lf 139649654702126) (lf 12953313437) (lf 12953313437)) (node (lf 97926090784102505085681668) (lf 16845684774) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638241477) (lf 3293449)) (node (node (lf 11611234445) (lf 9371900838335818137628) (lf 11611234445) (lf 11611234445)) (node (lf 15772262603) (lf 127552476479496) (lf 15772262603) (lf 15772262603)) (lf 68726792233005) (lf 3424597))) (node (node (node (lf 13422895238) (lf 12214255632) (lf 13422895238) (lf 13422895238)) (node (lf 100617327796375) (lf 7822320306140008218676) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 108864805060676) (lf 135804250415315) (lf 135804250415315)) (lf 136905641205973)) (node (node (lf 954862087049461892) (lf 117658213859356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058221) (lf 1130481580922486792) (lf 12685058221) (lf 12685058221)) (lf 16980353237) (lf 136905641238713)) (node (node (lf 88255274414894044026257412) (lf 109964048269376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5839069255) (lf 1130538759554515012) (lf 5839069255) (lf 5839069255)) (lf 7986798663) (lf 3490079)) (node (node (lf 11142328850567594819598) (lf 1080958476085461032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886822541) (lf 6789140487533087719438) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590573) (lf 3342691))))) (node (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 11745419407) (lf 1080962874132037672) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472097464460) (lf 8781388847497343172622) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8855504637150434525356)) (node (node (lf 11476770955) (lf 14362001424) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 9371846808334429126708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 130855037943876) (lf 135804250415255) (lf 135804250415255)) (lf 139104664330421)) (node (node (lf 47830836371463) (lf 139648446742556) (lf 47830836371463) (lf 47830836371463)) (node (lf 16980091037) (lf 1130512367248523272) (lf 16980091037) (lf 16980091037)) (lf 1826911) (lf 1121531563521802424)) (node (node (lf 1026915284114751620) (lf 136352327729216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575462789314) (lf 1130534361642156102) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15638257863) (lf 3260709))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 1144024264971190312) (lf 3691421747) (lf 3691421747)) (node (lf 7584096333) (lf 118757188632596) (lf 7584096333) (lf 7584096333)) (lf 140203773452463)) (node (node (lf 112710479093893) (lf 139646432772112) (lf 112710479093893) (lf 112710479093893)) (node (lf 11511308765289750364200) (lf 9298059833138968330294) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332287348809) (lf 134156391448686) (lf 53332287348809) (lf 53332287348809)) (lf 69826975031351)) (node (node (lf 7896026205551422750854) (lf 13690830888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 1130522263121756172) (lf 12819292319) (lf 12819292319)) (lf 942183) (lf 139104664527037)) (node (node (lf 1035927981061849222) (lf 138552693194836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286981) (lf 16846258284) (lf 5973286981) (lf 5973286981)) (lf 108807751456828358694338600) (lf 3359031))) (node (node (node (lf 1543577607) (lf 107212987695134) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025198314593337364) (lf 1144050653250650152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158341) (lf 8781541981979301953572) (lf 64327135158341) (lf 64327135158341)) (lf 16577896691)) (node (node (lf 95668115988618) (lf 1116998268757737488) (lf 95668115988618) (lf 95668115988618)) (node (lf 1564861) (lf 1080969471202164800) (lf 1564861) (lf 1564861)) (lf 136354006221000) (lf 140204310192311)) (node (node (lf 8117414155484147122316) (lf 131952938975276) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 16845488142) (lf 581699) (lf 581699)) (lf 7315726437) (lf 3162371)) (node (node (lf 15772000427) (lf 774704904257503260) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 91268592222216) (lf 128107668906181) (lf 128107668906181)) (lf 15906726091) (lf 3195205))) (node (node (node (lf 13356032135) (lf 1144024264971190307) (lf 13356032135) (lf 13356032135)) (node (lf 9002857884217955877012) (lf 864786792409727022) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 7969876246530466807864) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 112434528969722038816768052)) (node (node (lf 46732801187861) (lf 1144046255204073488) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389140541) (lf 1117009263874277460) (lf 8389140541) (lf 8389140541)) (lf 9224371956932425629850) (lf 66528306077753)) (node (node (lf 303139) (lf 12080382004) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 1130534360702631992) (lf 125907840344261) (lf 125907840344261)) (lf 16443547845) (lf 3457297)) (node (node (lf 15906218149) (lf 86867861372958) (lf 15906218149) (lf 15906218149)) (node (lf 5167996997) (lf 6789140486433576091660) (lf 5167996997) (lf 5167996997)) (lf 132507057873101) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3195253) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 1080963973643681832) (lf 131403384938639) (lf 131403384938639)) (node (lf 909383) (lf 8560117990604973473806) (lf 909383) (lf 909383)) (lf 1957999)) (node (node (lf 13624500363) (lf 16912449552) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 9298113875234985246772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 127556637229126) (lf 122609976533143) (lf 122609976533143)) (lf 9298276040563618382004)) (node (node (lf 100615985488019) (lf 100066161770526) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592287) (lf 1130534357481406472) (lf 4362592287) (lf 4362592287)) (lf 6510338079) (lf 2056315)) (node (node (lf 30239724216359) (lf 117661166649416) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 1130534362850115672) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911015) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 1080976068271767592) (lf 12282388627) (lf 12282388627)) (node (lf 6510157841) (lf 118757322850326) (lf 6510157841) (lf 6510157841)) (lf 1144046262788341934)) (node (node (lf 918828892453707914) (lf 1080959575597105168) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 136901614297269) (lf 9150548930943806783542) (lf 136901614297269) (lf 136901614297269)) (lf 66526963769429) (lf 136905775538359)) (node (node (lf 1302683) (lf 16107044904) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 1130537656284774412) (lf 17114325151) (lf 17114325151)) (lf 106994141370981130044981282) (lf 1139548160517701820)) (node (node (lf 57727112241189) (lf 136353804124246) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 1130538762775740532) (lf 48933166948361) (lf 48933166948361)) (lf 136904835915977) (lf 3277113))) (node (node (node (lf 2617434119) (lf 112155286634531) (lf 2617434119) (lf 2617434119)) (node (lf 134702322573477) (lf 7379562415175108132908) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 8781695104366632828964) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056519836713138)) (node (node (lf 1140973577) (lf 109957605818384) (lf 1140973577) (lf 1140973577)) (node (lf 2056381) (lf 9371864833728054919240) (lf 2056381) (lf 2056381)) (lf 104576584825608356753915930) (lf 9372063017957968232630)) (node (node (lf 10671546511) (lf 98967723868206) (lf 10671546511) (lf 10671546511)) (node (lf 1663171) (lf 1130533258909286422) (lf 1663171) (lf 1663171)) (lf 7852630117) (lf 3416479)) (node (node (lf 1417261) (lf 7379562406379015110684) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 8560172030501967134728) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1941613) (lf 3342661))) (node (node (node (lf 9740061023700435124228) (lf 131954482479200) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 65424767508519) (lf 819754094670823476) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 9002983986652628320312) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 136905641320629)) (node (node (lf 99516339626117) (lf 94568469331996) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094009373) (lf 1117024657037197408) (lf 4094009373) (lf 4094009373)) (lf 6510321693) (lf 136905775554793)) (node (node (lf 1400995) (lf 109963377180726) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 16845832248) (lf 125908377247941) (lf 125908377247941)) (lf 1892455) (lf 3440925)) (node (node (lf 8707709974640019669132) (lf 9150404802561591132190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7315496973) (lf 7969876222341210996748) (lf 7315496973) (lf 7315496973)) (lf 139104396091621) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3162487) (lf 1597587) (lf 1597587)) (node (lf 16174817455) (lf 1080969471201902632) (lf 16174817455) (lf 16174817455)) (node (lf 794701) (lf 129751902421006) (lf 794701) (lf 794701)) (lf 7584210991)) (node (node (lf 42333143965709) (lf 100059182333968) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524279136309) (lf 1116991671688233012) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061571222) (lf 130856380121176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023543)) (node (node (lf 118208171532423) (lf 138549069316126) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341879) (lf 1130481581190922252) (lf 8523341879) (lf 8523341879)) (lf 1040479) (lf 2089211)) (node (node (lf 88859811120685952352403462) (lf 138551887888456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 16846094424) (lf 57729259987013) (lf 57729259987013)) (lf 9076870068535266164902) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 1080980466318344232) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 7305739405685070168100) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7584211053)) (node (node (lf 2080514063) (lf 1080962874132037648) (lf 2080514063) (lf 2080514063)) (node (lf 1116998273120780468) (lf 7527172407557188288576) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 12691900407449987481672) (lf 136905775440087)) (node (node (lf 10478164998020038606868) (lf 95669054717996) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187619047702584) (lf 1130511268139532302) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1876163) (lf 14093884496544902529086)) (node (node (lf 31338833158153) (lf 16912449632) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047028745) (lf 6789041405042750504968) (lf 7047028745) (lf 7047028745)) (lf 136905372803273) (lf 3350935))) (node (node (node (lf 10134560903) (lf 107214061436974) (lf 10134560903) (lf 10134560903)) (node (lf 101716973625493) (lf 8855337969871575646252) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 130852890460196) (lf 117112149942421) (lf 117112149942421)) (lf 68727329415221)) (node (node (lf 5570224147) (lf 1135019264605519888) (lf 5570224147) (lf 5570224147)) (node (lf 1466539) (lf 9371909869724328706120) (lf 1466539) (lf 1466539)) (lf 2056413) (lf 2039929)) (node (node (lf 14966579343) (lf 116559910174766) (lf 14966579343) (lf 14966579343)) (node (lf 55531042086981) (lf 1130531060959739942) (lf 55531042086981) (lf 55531042086981)) (lf 6778560549) (lf 3178761)) (node (node (lf 11068532865973856059428) (lf 954848889352650780) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044953874296258696) (lf 108860778528776) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 68727060930637) (lf 3293511))) (node (node (node (lf 9195012228) (lf 11543085072) (lf 9195012228) (lf 9195012228)) (node (lf 101717107859607) (lf 864790090944610356) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 130854232637496) (lf 65426915254295) (lf 65426915254295)) (lf 139104933028069)) (node (node (lf 810733704834072708) (lf 105563585773596) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559213) (lf 1144052852273938528) (lf 12953559213) (lf 12953559213)) (lf 6241755165) (lf 136905775456441)) (node (node (lf 29139809902597) (lf 136351656640566) (lf 29139809902597) (lf 29139809902597)) (node (lf 8412670170696942895236) (lf 1130533261996294212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274535) (lf 3359007)) (node (node (lf 11142328850567594852390) (lf 1144001175227203614) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871693) (lf 6789077437138304417806) (lf 130305886871693) (lf 130305886871693)) (lf 139104396091565) (lf 3539297)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 131954281660588) (lf 109957605818408) (lf 131954281660588) (lf 131954281660588)) (node (lf 925793) (lf 7305739396888977145876) (lf 925793) (lf 925793)) (lf 140203907735783)) (node (node (lf 95118293049483) (lf 116553870016528) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737953542185) (lf 864791190456238134) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 135255500439656) (lf 1777753) (lf 1777753)) (lf 69827109511255)) (node (node (lf 963857191810515078) (lf 12080021544) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575607) (lf 1130504670935449612) (lf 12953575607) (lf 12953575607)) (lf 14967038111) (lf 14020088513050675347516)) (node (node (lf 127005875298439) (lf 117661971955796) (lf 127005875298439) (lf 127005875298439)) (node (lf 4899528713) (lf 1130538761970434152) (lf 4899528713) (lf 4899528713)) (lf 57731139051561) (lf 3457327))) (node (node (node (lf 13221666949) (lf 1597456) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864341) (lf 131948912312360) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 7969876235535350530084) (lf 16309215443) (lf 16309215443)) (lf 16175194345)) (node (node (lf 96217938911367) (lf 954863182198259728) (lf 96217938911367) (lf 96217938911367)) (node (lf 516157) (lf 9298059838636526469184) (lf 516157) (lf 516157)) (lf 136903762026697) (lf 140204310421687)) (node (node (lf 14832345237) (lf 109962706092076) (lf 14832345237) (lf 14832345237)) (node (lf 1581247) (lf 1130537656418992142) (lf 1581247) (lf 1581247)) (lf 1990891) (lf 1148555360443678910)) (node (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 6789140484234552836104) (lf 110514274869385) (lf 110514274869385)) (lf 1117024664621465800) (lf 3506497))) (node (node (node (lf 11208351879) (lf 900825483422728227) (lf 11208351879) (lf 11208351879)) (node (lf 6936804533563976614036) (lf 9371900847131911159852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 107763280150566) (lf 134704738771093) (lf 134704738771093)) (lf 68727329169461)) (node (node (lf 12013723795) (lf 1144030862041055248) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150015983770) (lf 954875277631717452) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1826971) (lf 66528440295513)) (node (node (lf 12886196380) (lf 100067638165556) (lf 12886196380) (lf 12886196380)) (node (lf 97926681079912863791333380) (lf 1130511270958104632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241445) (lf 3326217)) (node (node (lf 15906218155) (lf 1080949679992864796) (lf 15906218155) (lf 15906218155)) (node (lf 13758980235) (lf 129751499767816) (lf 13758980235) (lf 13758980235)) (lf 110016824881924623630630988) (lf 3539285))) (node (node (node (lf 13422895236) (lf 12885426192) (lf 13422895236) (lf 13422895236)) (node (lf 135801968418967) (lf 7896107282434980642868) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 8560262135479863541828) (lf 119311441748119) (lf 119311441748119)) (lf 136905641205941)) (node (node (lf 7822230220957683957892) (lf 10469769244) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 1130484879457419272) (lf 12685058205) (lf 12685058205)) (lf 14832803997) (lf 136905641107641)) (node (node (lf 125906229502117) (lf 116561118134336) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 16845930564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986798631) (lf 3522847)) (node (node (lf 11745452199) (lf 900815587817930792) (lf 11745452199) (lf 11745452199)) (node (lf 130306960629901) (lf 7231862345302922264590) (lf 130306960629901) (lf 130306960629901)) (lf 130307497500845) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p22019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20843f084b69ba3170c2f0410d81aa04326e7c2071a5136a66d487d69b9b0ff41ba4dcb808e01d2695c3fb07ea139a3fdc1f101891f361a68585078234aa355c6ab0a851c9e025857c8c0f20843fd852e83bf180c303872703bd069e0b681a68e971d2c3e64817903e205a6e4c55d0b79371e04280c48163004c0584d7382d201242bfc57f1ae5371613c81a69b870d1401183609b8317143154dbf88e236f613581229b670d2c6d94dbb83960b7a07fc14501fd36e60118d9e9b6700fc6d94db782d216040ca4db58b1234ba6d9c3c706ed15f61a3857d08e60dfa6d8c6450d5136be00280110ace116c1bb4dad82760014006845d01f136ae09d81649b531fac3c94da789b610026d2c2030c8512060f583fd015911fe240847f09cd368e2d38da19aba1ffa6cfc3450aa611241b0449b91ca184c47544998932136424d4cf980ce33e26cec439092d366e32385670a85366622583608c5f0d2c31745a984e616a23aecd8f0096200c03a828d8fd61d72145c28b05a20a326cbc55b0df616f26cac55b0dfa16f26a9c1671aa516a60b48d928a8305a413781b3032a20a42d4411d8012001408e41a58a8214f4103805f0349364e2bb804f03290e1e1a683868f231e44404876884d30f3403e426584d20b241324ce980ce33a2092c02f00ee002c0564121824a00340904d2d8d6a34b234ac16b0072060a347c0d901ed183634a85350d1d182630685330c11364638884f5013235042ee81d9105720ac3cdc80b0f35363e2ba85a6831715ac0c54d8d88ae139a6c5c08501553626323868c9b0f191c6c2c5670d19360e1928284996f07ec3898cb69b03036407e4d7f81e6098a369c08501591b3e367853d0da5358e1628d63104535f60b681a98b2606a26bdc0c5038a02140f7497b8d461a7c4bd4d798d9a1b2c14184949aef10ec327480f9042203a061c085018535d60b781c5003135ce13781949ae3003c2a14179804205e26b7c34700a60dfa6b6c787102720244094d6b84520b7a6b4c03f01f1359e0b6858f0a8522e631687568f071e0c45c865911691e0e32d865d11b905e60b3839f035a01240bc80730f0620843ac48298c5a1ffa40ec7d1103e1d5a228c4510fbb20a440e87dc9acb0d2c1e4803506ed192e2a187190c96139a6b1c8330f6135860b38ce102f9209618683348e9f20943a7881b8fde148a3a8c75110350d7e1a2835e9abf1e046aec81f0fa1356e1378a089ab3059c0bc471f8e221c7a6abc05700f13556443887d021221ca3c2c3450a960ea41af47618ec21e120efc1df05bd354e11d854d005205ea6a8c54b075a169a6a7c2a70f571e3440f87aa9a9b070c04580c09a971a1c3964d4981b203e2059c521065e1d0a057c0af000e02ca69fcd3f0a45351e27d83650805351638b851d0d8e1d026a1c12b063202ec0a64d1b86461c5c35587408d070c3468d46718d0619c42a14d4185e217743914d3f867234f63f987f50f7d34ee38b83230e851cbe0948523089a04da080c5010e5d03ee38a872d0e5e191c2b0854280ff03ec004810080fb01fc002807c9a73015c03e4373807e0dca69bc5c907c50e3e032838e9a6b1c5c355874109b2193a699c8310fd90e3e1a684910b220e3a698c54d02f134be0b68277034d34b6194873e9a57120c1c64d2982da16240d24d27829e047c00980c29a4b08c416f4d2389f6101a690c6810e11347e11482869a3b00fc07e4d1b85ce0ce23d6cd0b0f59346640f87fe9a2f05b40d24d07825a341a68ac2e319591d1638b87448f5f20243d74d138872139a40ac3bd1a091d2e3a588149a23342c4004d0f8ad601041ba4d0d8fd61f320d0c16d0341342e41087829a13053c0634d058b0e34023c5c0db05bd1d360a78d0482671d343c5409182660242102c20503fe0b7a3f1c8090fc5341e27382cf028d0e261a683889a030d341c54cf9869a3402093c013024d1dde67c87769a0b030c009811c9a071c5c0d4858f0b261d12680c595071533fe2c981a699fb036408e4cfb826a059267cc8330fd933de07880eb003114fe29f868c99eb13ec2334cf3869a0e3a678c34d0b2a0e3a677c16d0b2a06a240cc43908d91d8640c8760900f20644034ced8e2a1cba675c8210f8d33a62ca81a699cf1db43f74799904e1e62672ccb30fdd338e4c5815d120d33863e687eb0f111e963e388210fc11dbe3d2881d0edd1cfe38b873e99bf1f1c410880099bb196c17687208b8314c436645bf8b7e14c42e04cdb8a6214cc3144cd9867a20b266bc58b0d99330e1778cc299ab20c44114ccd85d63332669c28f05ae0842668c16f02e20b7a656c7130c2632b2667c715060a18043984cb98e2232e2666c71109f2196c3904ccb8f761db6413876c999332ec19a47a3904e1e8a663c34f06a2139a662c0e50ca211a2661c4f90bb21c8a660c229197f070c17e82de997b04a427c8136997732cc3dd4cb989f21c82317c56706ed18b640f878c819318b429d862e818f031c00580c88ff320ec3e0c3350eab1d543e047498e921fe42974cb78e7620de41b879f90161e7a3cec8330f3932d621c84689967209c4124cb190661dda657c8390efb1fd43be4831906620c2656c3110a2e1cec3b9c3390ecb20c441987b88ea70b940948339012a1efc09c833d8ea61dca19dc76d104e1d9215fc33d057e0cea655c3dd0801) (ReplayFast.packedGroup 6 0x1240da801e880b101426a840a8ff718b43fd8d37002636f23fdc58100a618b43fd819297eb152c6f38d76841f083c6a044b39b5235da22cc80119d610643c2445588b2115200dc01b00b212cc5fa8cf118012fd600d80591a96353a5f9c0511b192f9606c8d1c8f8f164c68b44b38036016462384b28f870594317c13b04c912ce678862e879b20042d140878b96021c0b7404d99be168a00dcc0900361044620807c8037104403e801b009a0f341e18e26879b311402d87c6809b312402d804c86830fac3c2404d8826313c67986df0b22163462a401b80fa0e443e183cd078a0f2c6258bfb180630045ff804d0b02006c5fa847506fe1f543f18391096a221c4d784330b6e26b20cbc44b0965006e2c080571a8637145f28009003600c41f6812317e609ac225835d0f8a18b40cb81f11a9e160c31f862b1b82088410e85cb068207ba625c411189538b60f581249c57156c2c286ef0b71312e03e87c318830f146244c1d86520b7a3e1cc090f86389a603c5470c76168a3e1cc3300fa0efc02d83910f8630145ff85770a96375c5f28d7719d620042d18639180e163467947c380fa016c1e187c30f8f104c679858d18951f0e03e83911882016c6ec805b0826313c67985770a96163460e87c319d620042d1841f0f8d310603e83bf18811f1e3e387c2925712844954c4180b63102082c4a9110d000e08280029c5304ec03f4e2788223122627c41319e616346274e258a961bac0ca4c41882633cc2c68c409c4703b40714e218a921b9c2d34d77804e35da70fc55306c1387622e83769c37161437b85bc9c3300d403c4e178456038a6efc5850dde377a70ac22f01c537fe23384e10805311e02c8d4a8c5f104c2088c4688c7118c3174dfd80b60e222a0c6e10a81340e02d8d029bf314840ad4def87be0242669c32519a536de37d846c9b53337c6c84d9b9b22152c015880119d60d826ccc4a9131d36462a585a49af336a469b4d7787da1e126a9c70d0c8e1c2a6a7c411081e301a6a5c2091a83163c68b4d318b2a0e32681c5870719077e2b081de8e5f13bc3974cdd8b2635e2661c58b1bfd15062bb85408ebb0e943ae48338aee37e2413c0491a9d20861788d908e9b01743a6481f82da340a405c05500ed1ff61d08dee8feb012441047f38696366a3f5c1671a611fa63888d408fcf1c546a54137825204da0a6c12b02991c96388872482fb059c0be417b82ce05ea09cc12902710d6e1a2835a86bb0d141ae4363868a0d8a0a5c12b0295065e0b4819686ff0d1c1bf419382d2064a39bc7130e6d1cf6389873c8e731c4c39c47e58e22330a3edc71119b91c8638887208e471c44391473b8e261cea3e1c3ad1b311dfe3e1877e8eeb1f0c3ba47b38fea1eca3dbc7f50fe51d7e3db875e8faf1fac3eb476790161d9a3a3c8270e8d1ed641987b48f4f20cc3d34437903e10da001c81f000514be3fe852e899f1fa426747b58fca133a3d9c7e7099d10de3ed8436858b1ed416247478f660b12001c7470005350e02b8dd69a6f014c6db472787461c9a0c5c16b031534be38c8d76869f0d3c69b41018e2a040228cc5191a851d0e0dc8d5286e70d2c1b9464f80c634ba071c13101c5073638c864e82df05bc0e647418e2e1d02396c7170e85068e0b681a287c70d3c1f14147825a051a0c4c16b031106160b58184830f05ac0c3437986960de22e6c71b0b991cae38a872c8e531c5439544438e2a1ca21c6c34d071908d60b8823486a30d44221418382d6060a0adc12f02b51cc638a873099730bcc65c437586960dd267fc06319fd37962c88de49b6b018c6da4dcf80be373a6a2c3291a8902ce38b80b299df019c6774d0f8696343a667c501199d0136026805317f537de16b82d3050d364e31986288f4b0eb46fe41958aee05a46fb8194896f367c3d284b68f2318d42d1410d809e05a408687911b25384e2c88d009b631b646d8407980b601e2708c05b1a0136660158d989c1f16346804d1980b201da3c6c5750f1a34646c74dcd8ac63732706c221197e088a6e2c05700ed33061928cc09b7f08dc07e47d180b237123cac7b70f291e360b483470f1a1f440ca8dbf06fd382e1ef84069c13015403b8e07800e0312414c8290b49381601a83c91aad380e02b8123001201da700c58b0b8a150a6ffc34b0c8e366c31286d49bfb00ac6a88cdf1b3137ee02c807a9bf306cc370857f1bef20a42d34cff82da0a0c67f4d2780ae349a6e2c16d1b8936661a2854b1b3137b601180749b1b0d1c6f6446188c236326fac2ff02c90d861a283609b671bfc6d94df382d206526f8c30105bd06a6031816d050606a26f7c5490dca363a00fc01f00e937b623a837e898b11742624dc58b2637122e3c5c709cd37ae1b284c29bd3019c6784de799be363a22ac45509cd37961a6806509220e326f1c4fb08d1208611f86dd1a9d201641088049bc3154c22786669a9f06c41378d4f0afd36ce22d84c49013157422e8db28f6320cc3d882c48ed31da4404875a889b11342594ddf8c8e1b2a6eec03100f10e2e1a68587078a0e2a674c16d19d10a2e35d828a88df117c264446b88d6134c2374ddb8d7612621bbc34b06ed376601880769baf00bc03b4dd5805e01e26e4c3cb1b91049e09380c09b9b0d2c01d8dcc9ba709ec15d425584aa092c16f457f82d215fa3e3c7c70896)) (q (ReplayFast.packedGroup 6 0x594797c2fd01e602a40a344f58bae13d2794c4bf01e63ca2796c4f91d893cae1b3856c9e530d9423547e58fca13e466c8ec49e4f150c35c819b050d3c7e32a86068d731abc35c85429e2b02640ec46218276097a30ec61d0c42150a026c3b900993bce2bb8ef29d170b9c7454ee587463b925fac39d17e912ce1d484b29c4b0eb47124eed8d023bb2749c31b1d253c1e27f8f148f2315c43c84f058a923c1a73cc5551e0932de28b8cb68b7b15742de4e3f8a3639e200fc3b9003d36660248e3e98ab00b462a44818076120221bc4b11b310d261a4843689ef0bbc27b4f118a363c7a735c3171cd53c361808f109db30bcc7864e37805a38da6f8c0531be13a5e2788e969b730ebc6dc4e1f8056387a1bcc58d06f11c961788724891f00fc2474c4b8082312a760c5051d8134c60338d30831701040c54e01864634ec700874089ef13dc76c4f2589ee0cdc6658ed89e4703c40a34eed845203cc7764f218eaa1a0a78fc31d0e7139ae2898e6a9e3b1abc35c8ed69e370b8c1994f1989e63b12785c4f71e153c5e28685229e2b03cc34084689e2714242778522964f188c0594b25964e2c942734d338a4634cc39c4f118cf61ca2787c2e71cdd3c3627c81389d1b00fc2308e8c8c0318040804f0b812e04e26fcc32d0c461cfa355c6b10d550fe6197852101661d0430f86aa87e70cbc6fc414587e60fe427340ff804215343ae40b1806e051405880fe88170124205404d8a9636e4372804c97f733ac6858bfa8f23151c3c84f0987963102712c1b31c493c1e2b986d90b4d3c16120817a9407113c1208a02905320a40c94f0384da0652780c5571e0104ce2ab802d02653c060168f008267387c12081329ae300b42ab8d58802300446b84f0186be33846ac4eff90f6039c43841ed807207b26f0c0411df51d2e3a58de09ddf19042c48eee83db15940f681869b9316146e44e338c8215647194efd8b1618aa77dc1e71d5939162b48e449df306b40394ef79c8a062412b84689deb146c0a64ef38a8e06d42d24ef189f20bcc3914de780ce379a3dec79b0f79057e096812f02bd3bbe2ac85ba8a7f14fc3024eed855e098a775c5830c513ba6025837e9dcf15cc36f85a69dcb012c771c1b700e93b8629d860a903b11cc40e45bd878e1c042de4edf81a201c276ecd6106bd3b6e096812f02c11dde28787768fcf13f418087e69db3026c09c4ed78bce17c42a14ed58ac615842324e8b89da3a2a335c51f0d76046424b45e5860e14147608ced0cd61792769c71b0b92139a07ac0f50d0211aa764c111022e0062338c5f50a0210e425c83651d92119465586709da310e425c84668bcb17bc2f285429d9f19cc34285429d9b14347338d330a4532de0e080b90636186465b4ecb89de3b12733c3171ccd339e2778ec519ce148a764c5ad07020f3a763c0a7028d1dde0a687770a453b16177809502713b0e27f86791d830c1c39540898112139a750c5051d413a8e1718ea29d7f1acc28e8740954b2a94541829b14d92a96150829315493af619a8ebb8eca1ce275cc59303453ade27687da9d6b11040714eb380be0682758c4e505bd3abe18e851b0e753ab62b281869d571b5438544f589ea1c8a754c64d1cb11e863d081fa830b15940c24ea78d6a1d023d0c77d0f413a963ce81fa9ccf14347334ea383820762392c5dd09ea1c92750c30719d91fa627a87e89d3f19ec3954e9d8332360a74dc5f30bd2150a73fc5131cfd3a6618887389d03145c7404e9785da197c3904e95853e0cd2749c6150e753a4611482629d1f136c2034e8d8ac60dda664ccc90e413a2e19a8e8999761c8a743c4e1080d3a162c781a29d0720c439d47df8eea1f7a740c6130e7539fe34f87389cfb10e424a4275831e09d23d4c79f0f5139ee2fb8cec9cf30c7439c8caf029939de2c883869ceb186439d4e73906a32cc3ed4e7188721192737c4f10cb21c82734c5171cd139b666a87209cd71a9c39c4e69862e399e35087389ccb15a40c24e6388be1832730c03d0305397e081869705110e260328388903b01241d1858100ea20741bf4e5d90f202ec4394e5b8abe00cc0c34d03878a340a3d6ce35047a1eb26f8c58103251a46348868b045237c272cc0db0469049e0a7805d024d395e19785210e81383e0308e0e9c3f113c70f420f80be083a72ac23702f5394e01c81869c8715ac7214e51851a01ca5fdc55717f5393e00281889c9b192411a40ff806e03fa725c03d0ad209740c44e1d882e26ca247c3bb1c390de62478cf2869f15ac0208378811302241a74e4982de0b7a723c5cb02dd391612c81889c8701041bb4e418686059271fc1f30815118e01f84629c4f15747134e3d8276362a71dc2570311205603388149c6b08f471a4e3980ca341271bc55706bd38d62aa817a8b9b0f742e64e338b0e16ea718c22905111eb63d682a6917315ec02480cf03e601cc45c81929c5f161c38083c10b79389e1de83749bcf165468b4dc783b60b7a6dfc3ed124d36f623884c69b530d7c66f85a49b1b013c1368df29a9f08a419282889a8300cc03d4cf18abe061a099c7cf026605ea155c7ad055531562ab8d5919c20d82627c56b0311312e2b58186988b07940c3438b80b60e2a620c05b1a09300e01980769803073c1114bff8416371a5fdc02d06c205ec2228dbe881715dc0da8192803f) (q (ReplayFast.packedGroup 6 0x353602e8d4c9f2b3a1475c873e9f27015c02a815a9f2301640d34f8186623e044db4f8d8d6a395a79bcf37105d3e061738f8d1f0232b44d94f8f889231a27c6cf81046e005c4d984311321047608e8dc49f0308547c089b683fb18640fe4f8b8d7604641444f819f0225647c4c2e706223e1e19c8f858f723e0e4188e749e9313fc7a44f81846e005c20e89909eff3ae467781a100c612627becbc1035e2f720fec0b903f93dee0b1807d12b225cc49689b91322063c0d4806d17853de64b9829912593dde17387209eeb1b1c3a24f5d9eba26d27b9c67b1d813dc63cd877a9edf32dc4e34ea38bee3c32065c0cb17950fe6059861b07f1292675182e30f3229227b5ccc701f506a619785211d0a06a47a54f638bea040273ac5171ce93c467888f57995e052a72fcf111cbe052a7aac4d309c210227a9c41d143d3cf60b886249e571c8c66c8ed89e1713447474ec78e36071c16f4cc185fa05fc33f82609817146c7854ae381523d8a524c7bb06711e9e0c78c0a8c5f292479689c882871e9c3ce818f0532050a313c3190299188627c82f3038a04da27ac0bf19810dae0778ec6849702d418c8f3c838b336465c415f8f361dc20a1c275058607d200bc1631372259c125815f15c60dac10d801702ca050c059861f065e1c5c09782fd05be13d40e381c519a2148472b86270fe6191c31085370be616cc0bf868904be03a409f80ef080a00641f18f6a8c4f0bf40ed82608c433cac2a1868b09fe331a27ac2fd03c218820a1cf6f0166187c30d822d05ae0cbc097871705fa334472b86d102863d0c0088543002a3d5c0628c108287187c30d822d065e04bc38b82fd19a214840a180a5013e02246638ec908fa150c74d83f30b6605fc7a94017865e04bc38b82fd19a2148431380b302ca186c30f862f1e5619fc1fc801709e918be1978627025e1c5c17e8cd105ae08ac27a867f02fe18bc7a144f59cae1acc059861f0c360cbc290801109ea048c0ad4f4385fa17cc0bf81ee89eb02cc30f861b07f200447aa4089828602a404444e980c6345a1b5cf4302c6086c290812f0c3e186c194822905ce1c5c17e8cd102ca395c35f8f2b0ca21fcc1b5882f0eaa1a0c4ac436b8d8e0ca4097871705fa3344290861f0c36047c390871f09d2173c6638dd30b6605fc1b584f49b5703a40778018823f0ca411485b70c4e34b435a8dab1a8a186c30f8e57050e0a240088d67002e047a7b7c9b5053625ca7b6c36508093da61b3868909e935fe17f8d7e9ebb0a944964ae382be3d744dc4adf95c63c3c56f4f2b85fa0984131817f027e331c2a1481f81e605920d4c1a9103e017c1f9415f82be088269ac5ff1e55330e16b82cb04c1330605e8018997f13c4391486f845a07320afc9b912ce092c0af474b8e96387a3e1c26104c600f40c3415f82be088a313c22d0cde34d20afc15f1e851896115801882bf1f0c196871702be17fc65f415f8c4a189c196871702be108c4374cbf82ca070c17e812d0a0602a465f81ef049a051a3e1c625065a082c3e1860303ce15842b1855902ca099407781630a42395c0ad838f1b8a0f4a3e1cf6903860bf46608cc302fe156c3e181ee99871894313832d0e2e057e0af8cc29983082c66081629b5719fc3824cc385fa32fc668822d0a85330619685211cae056c0b2832d0e2e04bc65f822b045a0e3c17e8cd11982189431381c31eda14dc0bf81ef1b56350c052809f04ca0f4c7648cc29edb00442a181230696121c1e744f5898613d27b5c7170e82139c1a8838308fa0f3a7b4c86f085621aa7b3c4fb06ca3d9679984648f43146418c87a09d4b3a943b54f638a06051a7a0c1ed04cd374e3628f40849726e44b3824b1ba63d7410d4f6187ba0f7c0b74f5f87a637ac1eb4f5d8c463d0a678c03919e13d6602f81a69ba7374c31e8f429eab00540624f4f845a0b7a6e9cf551ba53c2e05a814c86d70dac344856c93af275c7858ade9e8f14d429886d09ba73d0c10a863f0c3e058c17e8717025e14841978e571e8e374c0ad8f531af63d3c03082bb07a635147ac836b09853d6e16f8cd1038e150a7acc2fd0e2e08a435f82df038a071c00880c493d702e405b89ea9eaf02e442b4f5582be16dc10a82fd0e2e058c1978e571e8e1be47a983f3071e0f5c1e780351b893d4e6bd8f4f00c20f5a7a8cdc507e53d3e02a8d7a9e8f0bf41248dc69e8b004c0914f2980aa0fca125c24b130513d61ec83cf00b633ca125cf4509ea173c1738291057e1eec659872309e21c7c328824b0c123ca40b2424b84420bf40af85cf05ce0a4415f87bb19661c8c2748717065a32fc12581eb028e059227ac4f502be3d1c38b82bb02ca058c114832905fe148472b80b305be374c2e5815b011605ba7a3c15f065a1c5c15d816502c608a417f85211cae02cc16f8dd31e8d13d61738291057e1eec65989b509ea39bc4d08f3189f63cc27a6c24905bd3d167a282229e97148419787449e9303cc0a34f47841a056a794cf2913413d161738291057e1eec6598f45044113d64d984f513353d1638b832d1e8e266c7a281649e8f13d44d94f4583860bf409680a9197e09240f74f438166058a7a0c6bf0a853c562ee8f149e7f071c2e64f3d8a2a053279dc6250b993ce617387e9104220bc1608f378eaa0ce2622c03918893cd6084851502953cce27084009e63) (ReplayFast.packedGroup 6 0x1c5c00a85051d42040419780b319a21714788401581a6077c00a821e802f0ca4753401581a60cec0fe873303be02bc11b8101002a26dc00b8f791ef50056059861f0c3604b417f8717065e334472b85210452351435f82df010e05bc7a48013002a023c1a8854309ce04fc206c25f0ad2098a0fec9b903be034c10f80af05fe07f47b1833b0622034c7608ea10b9e077c2068959128a266c0e082e31e3602640ecc7bd03b1103633d88368677034c4c141fd937225640ef80d3196e07f2162c065024507f618d8a5114c63e14341410182c6034e057815d122602bc0ae89eb03be034c4ac81011289034e05782ff01a63d8c20c899a81a7256419080d3015e05740e08913136602d430b412981e618ba080c1c10c2e26ca069c0af02ba244c05782ff064204040ef80d30206089409589b712b21c4417881c1063214643be82c481a704ac05782ff02ba07f419189eb064204040ef89b712b2034c38882f103820c6428c87a1012602643bc860f13361d1c69d8503044a136c1308c4b0811040e13085650f85040605782ff02ba04b432889590206158408087170646334431e80c713d634ec39f85070c8e0c840e0812913ea211c4f3872513e6179c76b8ac91ba6164c2f587a713d904a60e0812d05fe1c5c66885610ca2077c18c814d0ef61e7c0fa8843025224b42f3818f1ba625ca081c1df015e0bfc0ae812d0206024c0fe871706460c8404c833b13e6140c0a3825105be3d84203433b820602bc0ae895903be07f419089eb0382024c32881290a061e843078e8f1a7507f6057895902ba07f2081c1df015e25640ae8101064627ac069c9b7128a244c49682f103820c6439685190ec61e5c3bd80d303aa1e7c19d4101881a02bc4ac815d13ee077c4a289b9122604040e08c0b016a0c7c3bd81030f3e29aa206c0af12b205740fe868103be02bc4ac815d06463afc4f589b7128a244c4d089ab0e220704095851909e210d428a87a10efe103426741fd83be25144dc8913038202d430c87a0825326dc4a2899b03821c92080c9b9136a25cc48986a1016a38fa057c16503be0874080812906021cac26887290f3a04a408083010e5217bc0ef8615138e1cac28089d5013202bc4e489e30c82270c3e18229139a063c0fe870513c21a8414e8bea83fb0c6c34b81fc8c2b077c10e8129060204043f387291ec6173c30a879b06411e7631e8d3a8f370bbc04a81c113ae1dc60af81d88c2b04a41808f630c2906360c68286825304a447f417386220ce2094c165136e256417a810105e60c8404a81c11e5a1dc43cd81d502e6098411481288ecf07040ea462f897632d2094c1290e220bcc190809503823cb43b587710f3607540b98261044a1ec418989728847147c0ad41fb8d6a0a220fcc63f0e1904060b282f503f21c54339868508460c8c0b08edb0166395c2908cd10b1607ec4228e011d9e040430d89d50856277a0fdc42303f205840598e570c1e0bd419187151db6334429086850ce61a1c33d81df0c5e1d9c4a281c1178a1e7405c8efd03f6172c189869112e51d9e0b080b31cae162c38a82f506463b6c668861b10863b3a317c6850ce60bd442b8e010202185620c8a68884723fc0fc868705ea077c4ac80b9128a108c0e089a1137226cc78c831b0c2a3a92211c09505de07047b18bc513ae1e743b887670f36034c0ea89b9125a0c6c19dc1ad03e907e60fc833b0846277a19dc1f90676108c578433b94ca0c860ef894483f3058409782f5064220ac38b8cd10a4218bc69d860f0c36187c31f88ff03be25144db809505de070472b86511e5a1c943b587710f3a1e6c0ea80b9067607ec0fc8313035a283451688551ea635147c68f691ba5299632881c4905718bc53289e303be3dba392c2f10e4a20ac78a4af78a3e04640ad4a658c5e299432881c5196e2bda7aec5910d9929960ef8a6314ca0c6c3288cb91f06208a30bc6170f412f163cb876b05de02544eb81d90b9e0402396c31919621e740a681fb0a0e1cb24ebc2ef1e32275a5e1c5930d9929ae0c681f4838b0714796462f8ca2077c53589c9038a18ba4fbc319063627da5decbc3177a06e45e24ac98cfe150c355861f0e7d299e27184d708cd077e7ce8f8102ca299c564821503bd39ee0ce821095973b3c00c819f022a3caa564cf8105fa3e740b285051cf60882533cf811f3a058c1958221064e0c241978ea314ce3de415f87b91062256473a89b894cf285454f8a6715962b240c786a103f93c4638a8e57016614842c58f6a906f3d744c141df85fa180438a81de8bd720dc4b941df825a14147608ea10bd607ac0ef8251028d040e28d831d04520a1c795869702063c427bec2f319792ace21f86ad0cde21ba556cab30d3e2ab2795c22905093ca602b8f28867b024c19e44f985e613e47954f2f9efa2f1a5dcc4ff1e5d2ede5da8bb703722ee27d7cb6f174206e45a94fad96de2e840de8b149f570b7c27280909f53164c02f8d168197032c5f64ed980aa3b6403b4fa78b0a1b3276cc00701810cee76c833b01a53d5e28a831d1cd604247ab4fa598e63e8e39e81b303622f727d0c31b1cfd3e7e12682de9f033e047cec2191f37108c4d94837853a26d239ecc5d178e06dc61941fd8c32145c0fe88370e790cf619e8ed89f3308a435a82868e5b183c3964f9780ae048a7c0cf811305)))) (q (q (ReplayFast.packedGroup 6 0x1d76373875c95e312c44464aeb8456388a574c5311dc12b8e625846c8ceb19d469740c1800e00140604105820a223217ec2fd1eb5276e27684ef09d6276a56fc3290d7e1f0252ac3f114a9269602d8d40933f269425484af133d094e1298f4c95971c5c1148c1c95932484498829b124526be7d28fa3135e06bc0dd8bbc935f2efc0da8c30934b26bc25089a4956b0b5c16582668c4b334431282de953332ec15f4a1585ce3cdc7bb4275862609d221bc437135e129c4ca48a985c60b9c4544a0580163d12180c66d0601275e27b8ccb067513f627e89d693ef04bc502815a83ef07040fb41859896061434a84048a37197428d41f58ca207d2346c5690d191e7e3cf89f715311e7e32d879e941b2fb40688bca940b09fc16f45258a4a28345028293142917ae197812d0e2e0c1c2f5464d865e3e3475f812284ff09fc32640cb81963042066c0cd1821275600389d4955b004c00680c090572edc0de882a8cef2ff460781bb176d17f62fe86770e51193606f82358c9a08d254fc5610d251fe63fc8e6a95170c0c5714a7789fe0c0c0528f22819b03345f64a6f8636302a535c51f1b39298651f817514c1293673281850d2a062c730810e8f3f1964545477b9bb200c400680fc8ef30b841718a4c8cfb10fc273464b8d5a10fc24942478882038c16c84e6844b164432541f581ca091a0c6c7790ef61d1c3cf8225031a07d2300c3050c0115b633e856c94d31594301451b85d6146c3424a65811a0f8a531c013001a03124f6c6b313d9294627d84e707ea11b24fbc65d15d103de01b80f68f8308c41434245844e091239dc7c10e7508ce38c823305bd27d617089ea8cf319e4667423f997a32e4072823e90771a1466c8e968f830bcc41a883b041a1f0228dc0e70a3527ce2bb8df293db12ec6ce49eb86220a8419b44438bea110a4f3c7b9106239fa2fdc5010bf5278e32386cc8bf717ec33b844293c30ca47ba49df8b0e150a4ebc6790885275600280c4939b0c9c57b423f8ca218ba106c2f3047d022e106808a939312fc386453f8ac214fa4e3c55f031121ae118866d1a5d21560ff8df6906f333466a8e7e905706dc6024821908a13846a3476f863639d22b6c36f0ad91cc665e8c3d048232e2348c63f01651a1617584f301ce04da339c30b066d0c5618a8f34838b196c0e246698082313a11fc76d196632f411f8cb88ccb156c34645258a4a29bc14f8a9e8a4b0a5414c8a768a371dbc12345078012003403b43018cfa150a0efc4db080507660ec8aad156907660ec8af50d462bb20ecc6a10d4e2baa0ebc6690a4a19920dfc2e303ad02be2a6817a802b02bc38a851b025a0054435816306560c0466885071372077c05787e70a363a842e78ec10cf60c04282882b04b6051c04987310e2a04b4342801510d6058c195867310421a440df88370622251478d82e303b120ae00a80af0e2a146c760812d0d0a1f9c4358163065619cc33d88210d22072418082290f36077c668850501a6051c07780e910862b2a410c51b025a02bc1808715002a21ac0b1832b19a23b0433d8731106e141c42a477f86161a8428b8ebb057d1cc643589828a3721ac0b243219a921032069c13b01a507f63678c7a83030c0434384fd0e6105c618e8ef4821f13ec20484e108d902be4db801502e20c9411481df015e04bc190810f02ca088c17f81810e2e148431182df1e96080413d815a830321040ef8321030205c408780af128a0a4400a8983057e3ce40b287b9106226e4188851a821f0c846fa832102e202bc0c081df002a08a40b287a7064a04bc08a8841106e2dbc10282df1e5606fc0e48153021e2514410898303fa0afc00c87bb06d632cc56f4181864237d40b88321015e2104421801504520abc08a812f064a077c3cd81650f3a1f0c0c0826301d204ec41543218efe02ba081c1b3178d02be0b1801502e20c9411481df05ea0ab410b8161025a1e6c0578717040a0b7c7958287040608041c78945136617640818ca1182e105464841038fca040a057c1df04521e9c00a8325015e0c820b8c171136d270e2088c1082e30054435816303be088c5938165128a25cc4c189b905e205cc3dc8f39106239ac4cd836b108621044d58171029e3b2438fc1c9014237ba0e8c1d10e3d1dfe0ae8015042e1dfa435c015042e3e6a42bc55f0ab6099228dc8431336146c08c817090ab0afc3dc883112e626d473489b882e30cac28f815b017e02f41b58171003203a475a4847897210e4422c36519e920ae00c84f503923eaa08ac1151d391f962b0860482e308ac16c817107ca0dac0fe84f4830303bc0c08264815f0bc448989b91366268404785d9015d1ef628e87448f4f0bfc7a480f301a5103612f840d030d1e862b286048f3b08a433f866f1e4d1e6e38d8dba8eff0c8447f87e513651df621c84b909f60d942324763822a043c00c47258e323d3a30bc0370072099230ac3011d3d17be27d8d128117022c72345eb99a2141a28dc9b51cfe26aa283c505025a3a8478885c5016500560ef8507002a057410d436b8a060bfc1b54015802a0d0c0b145079c820052267c6470b821a2a1a8c44109cd0cee1718338843f0c9c7c541fd825a331c281886a82531a046bf41018d0213fc09440d3881a394c12f40af904632fa047c51b063a32c44188e5e802b02bc17f812d03fa) (q (ReplayFast.packedGroup 6 0x157415580790a2603dc083c697119d000e35a86bb00f21bd42c286ef0dee16d42af85b10ab21574155851301ee1a5c0018083950e233c53f40038b6a1ad435d826b0dea161437786f70abe16c42ac855d055601e428980f705ce1c4434b8533144e24bc434886713e20a7c095830f0a2a0afc6348c7918ea30f43dc87bb0bae05dc11c8cb11c6e1d1c0a5814d0f8a020c08380028a67233c4c740f794ea03dc35a85330a8a217c5608cdb0c26315c11e8ca690bf2b04430885f18d231e463a8c3d0cae175c2e88e370f8a1d24308862918ed03de5098a75153a0a546388c7918ea30f417785d70bb2090455c8ab7149e308c26a84fb08ca102406e80a901ed144e4be82370a8a1a5c4c289bd12de1aec35a8229131e266466082610622144c49f82ff0e72176447c883519663bc24dec299124926166348c75187a175c2ec802d1db925d61778c70925f24bc35d86b515ad24be55086b31551233e18885131d7605ca256cc8d1bca33a4617826d18c50b3602c8ddc80f31bbc37b855f0b620aac2568079130a32d446789750452098416682cf1c19233e14c892e80f303d437786f70aba1bd42da85b1055631c455d807915a20bbe7c78c7881eb1bdc2da855d0dea271203cc6f50aba12b407a86ef0dee157c13280f30ab216d42d882ab05de233c6388c6905ce0994072807913a626f43398ccb1ef926f64de8aa30d762b5203cc395075e31b403c8bca937b27f44de86b512e927f634b83110a263af2256c5b112d216d42d889930b620aac4c286f50dee16d42ae84ad053e2716638858506aa31a2256c5b1125d0d561ca83af1796384463642ef9d423c3427e83050e5217ec1778ac7158629e45298abb142e2b141aa8175095a30fa177c2ef1442274c5408ad114ae2b3414f80e702ea026c60c80b117cd0bbe17789c5140e28dc4fe8a2f147e12b4073809b06aa30940588bee85df0bbc14f8a95151a2a2472f42ef95220c2c52d82ef1c9e29842568a8c85df30ec61a844913b229741778ae094b7319c61c8a8902ea29741aa8a5a95132a341aa8a8895232a446384a6194c22a52548ca91155612b45584a918d76390461b8e4f1522129c54a4e4f82ea29842568a5c9c830b1c1648de51a620a12467c5b113750aae2ac85b10dde390415589bb119e1bbc2ac82ab1c82223a60fc39518d6307c2248e4e986f30d41ca8c3698c331841ca8c5e9c9f090454748cf8dde16d42ac82ab086239044cb42ab8dea1bbc37b85b50abe157415588cf00fa238667a8ca308922f8c62c81b718f1233e46782ab0aba16c42af85b50dee1bbc37a898d11c1328e7388bd091c333d447089a2935b26b45e081ab179526b639e8bd11a620e545eb48e19946264c4d684a711c1328e21c846509f6109447044d589c2135423244259946234421288d2994710bc2148acc98a7399465148e19f3623824c6c5b500f9233e15585590abe16d437b8c530dea1bdc2d8898d0dde15142da855f0aba0aac4678e4e9c8f312463081ab18d9358627d8464919f17641f2807d119e391c43b85d900da2f445e08bcb17c600b4224823d1ac1391e2ec893e919f39d446784331816391c3b448cf9f36233a73ac21300fa39d41d78e71988606dc634498d9c9e0aac2ae855f0b6a1bdc73885d70bb225044c682131cf126362eb898c9cf301f42eb888300da39d65e88bc117960e540d58bd71bce2f1a6b0cd6106c510b62168433119939c615585590abe16d437b8c5398a601f45ef4c5398a606dc63a4e699a621aec67444b7889212da727c2ab0abe16d437b86f500fa33d66388c4d036e2f6a155c6f50dde1bdc2da855f0b6215642ae8e4f1cd2151436b82ab1ce233d427d8f649ce33e6c45042ab87ca320464c8e711902197c6388c4d066200b4155817a9ce3313464c8c71005a38d4670cce106c539a649789270bae0cc436b8ca318ea314c642823d005a0aac71a4e65992a11246424e5f895a3202729cd6d03ad393e37785591c8224ca723c4fb1ce1312662483951885390617d87288b8f3b54301871b0b8d388e1738f17177a1fbc3fb8cb30eaa3ddc36e83369c030b9c2ec8e89067537de17d8f629beb13bc4384dbb866205926bfc5af079d12a628484a90a4534a617581369057017c6944677905619da0d0c1a3034214c47274d49855e3e6208fc2af023d03fe0dd80fe8bfb00847724305860a17f20e5c1cb1e75350617f8eec9a6700a473c437980ca0de23c6c0530f191fee02e87fa9a270bfc6d58f3d04cd08ce0988232997b143465e852299b3121466c4cf5925212b44924bcd979a0ea45ec481b8a1e206a313c0b50c4d3366032838c99ab002c00280aa99a316542a1446788d2119c344803b06e91da63b488809817302c4404cc799fe124a65fc4e109aa11a265ece830fd932ee2868e98996b0b441638260994301242a04c91897e0f5a627c3d306960d9c2a147c780be1f1a618c009045603b42064c1d85fe3d22578caf111012bae21e8aea8ceb08b433a4c179c86079420244b1948e12c4513417385ce05ca607c5650c15302e25688848ed3129c443410b8ed2042a3e3ceb30f8e38c2602c429085e26325f5c55b0abe09824c0c97f094226025e2c311142926c64d384a113610bbe1778f24977b14346994bb784de1b845084af785fe3cf4131826102d636aa57ac5030801) (ReplayFast.packedGroup 6 0x2f8c5eb88151bca2f1c5dd804f04da38cc31f814d17c201c42bd8bc1047a06ac15387ab1be5030e1cd839f17b5020e1cd839319010166012823d02f900ee1c8807c803b1bdc37a8c7100b200741da8bcb1e120e6c636401d8dee016400e8bcb079601f200ec6f7018630ac023803b17da007476f86f50dee31c40618c2b01ee31b423a87571aba02c45f98c5d0af231dc10789c280771bdc07b8c6d138600ec37b80590dea31c40618c2b01ee31b423a80470106373c62e408381621f643af808300e230f201dc6f700b200ec37a8c71018630ac07b8c6d08ea1bbc63c86d7019e30446e7808518ba12040588c750fa61f542a78d0b0fc61134611813b00e2362c61e81cf004206b46ac40f78b0a1bbc37b807900b20ef407b8e27024e0ddc5b68b6f03220fd40bb84608323016403c83bd0dde1bdc07b83770b0a389c093845709f62db45b7814d028a05de2468386829b01e42c284071cee34141ee86ad0021049e07b837709f618bc1c340f798f200fc0208265184630f412089628187016437b80c318da0ef46f240c38dee33fc62e86f701861d5c6ae80b108e21bdc208840f182231dc31f820b01921ad409340c380961044608805d029e030c5f6801d1dbd020e0108ef880e3079462540598dee31a437a8c710dde31e402c8bcb1b721f3c3af8023010603dc615804700ea01c406780d118222fb46e78c5d035a30f40a5c1e519e103de37b86f500b201e407b838f07a103de2c28de518da16ec31f840f18ed016604186ef0dee1bd463882ef18d231e436b805908e2340c63684751856340c63684111a4e304202cc553071631b407b814b06b61f146ae80b118ba01646ec81971845052e1f283eb07da31d47168bec81ef154c3f08ceb06b6367c1f583ed005a31d45f681ed187902c62c08d6e81071bdc63486f518e216141c8835480f32634001c55d0dea01e464086f500f22f6c37a86f70b6a000c03c8c710106157c377802307321b5c6268c990f5a09ac25640798106000c03c855d0ab2157c2da85450dee1bbc36b80b101ee052c5f18bc1179600b4224823d1ca638d20a5c6ef0dee15142da855f0aba01e400180830ab202c45e880f787460ebc6218c8918d21b5c010823d02f61eb43c0878704d618b440986630a4e31f46f28ce918be363461640f59ada05ea058c0b117be0ebc64240b18dae02c41d183af18d231f46448c431bca008461687ad04d609b46748c5e816317642eb8bc117c62f442248d71005a3382041c0030aba157c2da86f70b0a1bd40588083194633d41d78395135a2f0435d81ab0e7a2f5c03381a681071bd437785590aba020c07a8c81068a02c403c855f0a8a16146268c99192a059c0d5802d047a175c2e885d918c605f46238f910f021e2464b86bb1a1a340c1b18c8d0caa15e43a440f5816215742af858501ea310c0d58c5f1b9e311c7c88c13190e1aec681841518f903d61d38002816303d400140838162020c155898881631bd437786f70b6a157c2ae8003010602c4470817712ea03dc14f82990356052c0188dfb18c2318a0a5c0030aba1bdc37786f510ae29cc35d8a930946320464c844f184d02c637a86ef0dee157c2ae80030162151436b814d0dea1bbc37b85b50006020c05886d702ee15742af8545029631240c880311bf6391c6308395035631a20c8c55f0aba312442b846b151e0a7c60f8c6882ef16d4620414b989a320464c8c71005a08f40a5414d994633d41d78bc117962f8c016829f0297075c6b6817c81ef310c62c8449189902c615585b11801020e15585b1060a088a001c079055615642af85b50dde000c0418abf14263a8478684fd060a1ca42fd89cf14ea2ae45278ab701ce05d404d85db183602c45f44083800601e42ae85590b6a1bbc37a8083144a13f418285fb143627e407b8a1881071bd437786f70b6a157c2ac855d00f2000c041829f187a1b5c37a86ef0dee15142da855f0ab2157403c80030106052c14f8c7102ee157437b86ef0dae31e425b8c6882970a7c6388c7918d231d461e82ef005a05d41b087c90f96201c40986610a52109c2f1408381062a1427e83050bf629f45258a7b01ef176c62940839e1a265a001c079055615742ac85b10abe16d42a286f70dde161437a851301ee000c0418a01130a0a64536408380061bd42c286ef0dee16d42af85b10ab2157415580790a2603dc17385450d2e052c14f808318d231e463a8c3d06220d1432b85d70ba2059c74a8e370f721f1441887490c221cda0a5ca09052631a463a8c3d0bae17647804083800601e437a85850dde1bdc2da855f0b6215642ae82ab0a2603dc2a2829f18d231e463a8c3d068a195c2eb85d102ce38dc3e28749029631740c8808308e224ba0a5cf5919d23ae46088c6d0412105463b4083835a16045e58d0318d9000e03c86f50b0a1bbc37b85b50abe16c42ac855d0556144c07b85390a6e1a5c35d86b500060c9c041814b144e0a7c6388c7918ea2dbc61e82ef0bae17641208ad3159e296461184d509f61024232803703ba07a411084d901ba13d44fb414b8d2e1bbc37b85450b6a157c2ac855d00f21bd42c285b10556144c07b86bb0d6a020c1738311029628744318865053e3a546348c7918ea30f43dc86570bae17444188e370e6e1f14308874882971bd42c286ef0dee16d42af85b10ab2))) (q (ReplayFast.packedGroup 6 0x3e62b4871b0e2a03e40c8c1e70c1503e638b8b991bbe3292027c4450e361c542ba8d9b0c66180c5d3402784c600ec26b871709c62d3472580f9088a11940c8802707da28644288a3506ba12fc25c87c519d628c45158a2d0c5a200434f8363089a013c2ba841f0965113638d87190e2a05ac2af85430b0a16b43018ca486c700ec1f88459009f1c5c5cf85410d9e013c5ab4191969a392c27184d701f21194222826306f600ec0c8854f06c60fac50c835b07a633ac40083f1024a2ca21f8c5750c7636421b1c3f106c6095c2b2844d1cc10fc672585530322153c222803d00760fc403e84bf0af607b46e2862e8af72d945cc86e71462105c52043f187e22d945868b990dce16ea1f8c03b03da2bec1f88b288aa72e940f68b2e8a9f152c2a98b9c832300f40c884598abe00ec38d87190e2e05ac1f58a1910a228d425f84b90a8628c4515858509450fc62bd854e824b07940924357804e0fc207ccb4d0c260fac1f6835701f10d662af8c4516550d5e01e81918abe311477d8b2a81f30fb41f58e4b0076166c07c8a1b06ae0d6403e8655163e2cbc5948afb0dce012c0c8880308b2394232ace4b03da2d945cc8ba50eba2c32317cb1f165e2ca43178b1a81f300f41bd83d30caa141c07c462f8dce0144781840f0c5e2c741078b2c8cab0fb401e807700aa04ec317c411162d16766eb8b2a8b37392c1bd803b0e2a0d8c12b8565174a16742cd83d28c27098c493461187d60fb45a481ed163117866bf854283af15a40eb425984b2299c349459f8e321c5c2c982790d990ea61d485a48b3b289450d865f1401166e01982570a0e03f22a4cb570d2e0b5416c8b63050e06c41378a0e87532c541bac1b516b90d8e01e8e3a86ab2e8436c8bb0860b06c46b941d78e321c547258a670d1500ee1c8803b03ae343c18783a91711075e01d83a90722075c721835484c7139426b840303da10020ebc03b07520d5413181d700760ea44048363160e0ed45c0426383ae0e4413185bf02960c121b1c39f07362c22182c4e509ae0d8c625840284c7075c01d83a909ae138c13186691b6e0c12131c2cf09ae0b64271868108d21c04131436389ca135c2fc840683af0dd401d83a907220b3c16c81d716162e0c62586691a1e390c1d18bb90a920d8a1bac3a900760dd41c8859b1a1d0dd61ba8b07072e2c122cdc3a900760e4416782d90b3a2c1c1d083971612166c582459d87520e4416782d907620e941dc8b711702166e62586691c862ee42a4c45b08ba05941a182628a5b14cc68743a9872214b44d283a88a67139426b8de100e2101a296c3b70c2112de36b87190e2e2dcc25b853316f912de36b86e10db22d7c25b8b7a8a5709bc50843a9875217ec1c88b0b160a312c3348d0f1c8614ac2cf85470a92166c2ce8b0d162217e43408a448a570ea458281e90b1a2c3c26e834d02d6135c38d84e505ba15ac1128b130722390c2228d0f07ca19a411b8c4b039e17ec585862f0a5614b41d986391612116c58886d90cce204440385e10c2518be0b583a9160a15ac2ed8b0103d2163458784dd069a135c38d84e505ba089458985fb161605a41c88e43088a07a42b78669046e0ecc584845b16221b643228667101a1d242e186139bc22c321d4c3a90c232e842fdc16b0abe11821c5c7190e2e16441c5438d808e0e322f1c0230681176e38d8719069a33422ecc8051e3e177a2acc4870ab116ee0c8857b99be144a2acc7190e2e164c14186d48a831c6438b85408a9f15d47108b6e8a83164c36545398e321c5c37c85328a6f1c6438b8f5c896f1c6438a84b68a67164424186ca8a2b1b946a845138a960ec46e144fd8e321c5412c86ff0d1912de12c868c877b18f41de44ad8e321c5c36586cd08e209ac24044a38d3e2eca246caa5153a29d414b8abc890335e405844618e361c641a689de88af00e40f286d288932d646528b8d00920ee42a042ab83d215ac1a5871b09ca0b7426e84d702d608942c682ab175618d465242ab83d216341a9863917462d6c2a3804910660e441dc8e4308920aac22d8b4b0fea2ea21f8c3f106bd0ef638d8715077911360f28b2a88932e045b98b8f0b1a07a21dec1e70f410e361d88dec8717120c36a4375874a0ec45b8436397160e94584435597120c3e5bf839916290c161828b0917020e645b94305860a2c141d18b70860b0e541d78b0685df117c34542ab8ad6123a153cb6f0dc22eca126c6df0dd62daa120c6e10dbe2d8211cc58b0c6107a638d871902d60d2c2b5854283bb153c22483eb06b5075e5c18b7507322c2a0cbc2fb0e5506462a583971b1d05f622485530ccd05de1268e58829b15dc2d341278aee20a207bc31109da388a041c3230e81013e1358d36803b0e4437a804f010600d400e8e6901ed007637a801d009e020c01f80350dde1bdc02080050b0a030c132839101ee0dec1c686bb123e248425683b517c608f45e040f781ee0ed41cf8c8c81ef2f6c1cd8bd681871cf40d881ab1781020e02780050b0a0e4437a8d01010631f41d38c8c809f1bd401d804f01862f441d38bda81870ed41d58c80809f1b5c37a85850dde01e400e803b01860e442dd837706ea13ec0278bdb1932323440a8de518c630bc0d8826d0c8205340388c4d00421eb2027c3910dea00ec06183b500f20ddc1ba84fb0b0a16ec00e86ef0dae) (q (ReplayFast.packedGroup 6 0x33ac40b880100662ea42098b3e806700cc2098bab0ae636c2019cb3d16821b643c8402b9736104c59c4027871a17ec5d080230002098c01d871b0e2e18ec2a3802716aa15dc0da80491de6049c3ff81f10c5a37cc01583ef1642311422b8531166e36643188b78805709ac1c685fb000201ac131803b0e2e286451a83d9093e0e2c25b8b7d14621a9c25e8a2a804f00ec00080230c76178c67588011de62d72011c38d0bf60d34000826300761c6c38c816b004e07b45bb8b9900460fb4595803900562e8c2c685430ad22e940198b590aee06d4024845703ca2cec0c180cf00e61d641468ceb1006387c7108b4904ae2d92019c1ed071a00ac1e68ba2805707b45bb838d0bf62e6431c8571000205ac0158b590bb615a45d2804d171a019c67485951bce009c1f68b2b007200ec0f2818319e608dc2428483194a353c36c8257009d00ae0f6802716ee0fb4595838d0bf62e64000802304c600ec0da88b908ae2cea013c26303220e342fd8263024a0004011806b071a17ec01383d904c61c5c2a587850f8a1f3c675862d0ebe20040158a3503da152c015838d000200ec0198b590aee01240a68df304d61a841c58ca48067152c015838d000200ec0b585db0ad22e947828ca50ab20d62015c38d0002098c01d81bd036a00ac5b28b5904b214e40338d4b174a32945d185730db218e42d14027871a17ec0008263007628640158b99036a33e45ac40018002009c2fd8b071cb6073c5b8855f04c600ec38d871702d600ac6228b85164615441f583570f92201c01986330c6e0d7a019c71b0e3237445c385830c7e21b42a14001871a098c0008169006600ac586403380b607b4019859c809f013c308403381f2075c01981ed0e362e8c2c6807b0a961c5c6bb8ceb1002364c01d85a30aee311c5ac41d7869a1c6c38c816b16ee2de42b2858d0a8503e613180f9032300ac5bb40f9807615c431c854b006601ec2d1880119d635dc02d82630056167203dc34d04c61c640b586d703ae01ec37286df174a2ebc07c81910b223a6a03dc34d0e36139416e84dd09ae05ac5c68b930aca1b641128b948067016c019807a82d30004131812580562e62000c3a9000101ee1e1807a800305a41a6826300761c6c38c816b16162c3c58285470c7616341a283eb0a8615a458883bd08562bec1f88c0710021ffc675880f102e0d040ee8e1f06b600045848aff0bb214a42258b0103ca1a5411b82570cc62c0c0d9812488971634674806704d633cc23884830d522c4a1f8c3f1161510ae31d85471aee33ac40085a307e315dc58083cd80ce352a1dec6d90dca1b9c5898b090a722c0a0b4c03b0b8618dc1d48b0b160a151c2b883eb077a2bec2598d770f8a1f2467588071002177c603841315fa05a458082071bcd05a6582834502d206cc3a48b030ca6096458843bd84c6115c2098afc8753016c601438d804e2e22093c1b50092049a12cc7190e2a15a4725825886bf3bac5c3435d9b3e337c28a4359871a2d3a12cc4fd04b1064638d8715181d049609289fb1092174c3a441258baa17744278748809f152c70f874b19d6149c1e640278e361c5c0c880270b0618fc314402796fe009c1f583ed04c600ac595845708222cea013c191004e013c38b812504160322092c4111671013e013826306f600ec0278acd07a600cc4058027009e064438b8cdb188a10441ac8b16809f009c13180f90c762e9a013c35f0322009c131871b0e2e0d745d08411024a115c58e81b5009e2bea092cb35162e06d40928afc86bf18cc5d083598e2e1c6c0c8835d16fe10446bb8ceb10020d621aec2090b1e18c21accb7f0a9615d401d8b47009e0ea20f6c263005506462078bac81f31c6c38a8a6880571c6c38a802a809f00cc405402b8aca0642013cb7f04c60d1c01d871b0e321c5438b816b004e00ac027855101f2157c1f58a19146621444278a3506be150c3e2856f0b5e160c2c285ad146228bc31b85d117561a643a440f9809e009c01580e504c600ec26b84e301f215a423681ed0682337c1f841ed973a0fac2278a2881f3013c2a880270056098c1a3803b0e361c6438a871702d603e40f683eb146621444278a3506be28bc2e885430f8a18dc2b7862d17361d246b3858b16ae2e7c3528d3683db03e4027826307d618ec51740f9809e009c015803b0c662e842a885750b4a20046758340809f009c072826306f600ec38d871902d6013c53380f90ad2075c36b81ed06b2112c50d88530bc10d6638d87190e2a2e345c586030b5616dc426854283db139426e84d709c615d43d28bf5171a07b459240f9804e03940278a6706f600ec07c8599079e286c225844f172503e601380e5009e299c131837b007636fc2a9844f1436214c1e783bd06b1013e01382630076013c07c835d1b7e154c2278a1b10a60ef41ac8b98877b1c6c38c871502d607b42b28b290a8616b4301435d84c6013c07c80270aea0d741f684b3145218e42278ba9077a2e921aec02704c6013c07c85750076154c2278a291b3610ac44f40f98e321c542b4868b0dae1bec5d08bf5174e07b4599404f804e0394131803b09ae138c2368569009e0d7407c844d143212fc518444d80760d7407c8417143e0d8e25f8a4086bb12e450c8417143d03e638b80f906ba0d8c20b8a3886c71c5c34f841714850d7651a869f1455) (ReplayFast.packedGroup 6 0xb642ad855d17d62ec4187823d1401011616a82d9050e018c144400f96de00045a9807d162a06dc26e84e3001e019c0318b8916a201145d9849d04e211ec505404580ce2e2458a800116a61c6c38c87170b26004436680030dae03fc5d0400f855601140078b6f0e36139416e84dd09ae2d740378bb3019e2e24032838b0a6e08945a88b9700f21c342b3826d174238945bf40cf80de2ecc5ae8b6f00022d4c03e8b15036e1c6c38b8581019e1e4c6f88d8d03e22d4402e8b4703e608e45d640cf96ba16040378bb316de00045a9807d162a06dc01087190e2e0a3468685fd172e033c5d88e350f0218b46f88d8d16a201742438b470daa07cc2c58bac819f1c5438b86f1099e36bc216844516fe144c5d0406f96ba01145b7800116a601f458a81b7004215fc3c787931a161f5c71a8bb100de01945c4844b07e101be5b7800116a601f458a81b700422d74022857f0f1e342c71a8bb10f261f5c1468b51009e01bc22580cf1711112e58a8727061e36bc5cb40cf80c2033c5a342ef80021c64167871505b20bba224c00116a61c6438a8237047a2ec437d866485df156c1778664885b1c6438b8fa68857362422f825e884b00045a98715046e08f411d8bb1169a1bc4731440f855605b438d871907420e545d08b7f0b1215742a144098b161c6438b8cd70daa11c41bf83a1003a2e821f8c2d505b21a5c1438d5a85b70aac0008b530e361c6403e8b15037606b45d08b5d1b9e05b42c48eef168e150c2ae8b7f174e139426b8401019e0eac1f588cc83a72dfc5d3800116a60b6c27282cf09ae2ccc0f7840903a629521f7c3230f790f3616b82cb04bd0f0e49189310542247a1dfc929125624b21dec98113050ea632387c0872f1dbc6578518871b13b45e242e586221434172434b89de3c5c69e812685cb13b41a5412785ca049a1bac2ad1a3d0d8e2868e9286c33cbc0d681bb18c90d7e191873e86b71d3c391435981fa051a177c2ef04bd0d365e8834d17ad0aae155884286af0d5c1ac8c9f0dba31ca1acc6d90dce31ea1abcc7919521b8464e434d872e2f721a5c2e71a7d0d16212842708590d0669e8336860f0cbc75f42ab884220fa131c5f51d41096634287df08a507b618881ec849b17dc7504241860e051a0fdc229065207ea0f6c2e113ce27aa0f4c2e7199107761888bbc83af1fbc6598e9683230ca46a441838d261c320bec51d09cd05ae10b816482d3142c291412786220cda092c65101ca188207cc09309f103d62c5863d1b8101ee2aa802d01ea05f2027c047009d01ae2a685a4809f0084771404d8dce1eb2020c02d06c100ee00a88a0806711d45a8402796de1bac5d0402380fa2c52000c0010066008c1e4852c804700040f480270b1616440118de10099009e0278041004e166400081e90cd200ec26e84e31a4201ac03d80f91476288c1c0849281f309041268b9480f70004019802300f614b46f083bf009b01345c2407b809e009c011800103d2163c6f08b5903662d92027c04f008101ae000802308e201ec0358de1171901ee0198001077e37f2035c023000237845c28473194901060928000804f00cc0118001004e0f2c6f08b98806700040198023008237845c240418082000429685330776013c1a740418066008c000856b06961c6c27282dd09ba135c0b5852d1bc22e145868b650bf6176c11283bb17320aac2244033804600040f4837b0a5a14cc6f0834f161a00cc020804d881e2e8a020cb65161a0b5416c85830b1e162c5cc8c9116b20a1c65281bd176d00ce011800100e23784299834f0a5a07a43348c4b008239140278ba5078e12fc5cc840f1746163c2c58b5901f232940da86d906c6107c5224023804600040f4852d00660f2c2fd8583160e103c5874033800219a4299834f0a5a008c093804f00661a043864033800214cc1a780230a5a01ec093804f009a07a40b480330b1601ac57788e508522b92093c3c9162901ee000866900e214cc1a78c1d00f6312a035c2a7174101360008533069e01c429680230cd215ac1a5871b09ca0b7426e84d702d6176c11283bb077e2c04584804f15f62c2c5818d2107de09340d98a30804700040f486690ad6312c1a5803b0e36139416e84dd05aa135c38b82d902d601ac011804d0c6614b40388533043216b41a783d7009e176c11282871a42049c1f780d111aa22f446c889d118a0a743bf412796522c745988ca1163d0136011806b000219a411b81e90a5a14cc1a7804f024e18dc0c183d70b1a01320c1c5830b0a16245d58b8f16ce2d6c3718826824f008c0008533069e013c296812703d215ac1a5816b030617ec2c18032830701ac38d84e505ba137426b83d70bb608942a48b9e824f0004038800109ae13940358599004618ec2e78407069e013c7d68126809f00042b5804109ae138c77b4023800207a401383c7009e163c01180710a6605a40938375174105a631d8ba0824f28bc1f78b32804700040138023097e0496299834e8047000401380231bd600046258669069e01c407ccc1d00f708640b2404f8002009c1dd8032809b18ec31b8b9a80672eb4015c40f1711009e2968000804700042998d0f09720d3a000c03b02d60004035838d0bf6008c0138de70b2a33a403385db04d615a46a5820719f233cc1ec8471090600ac0198b7908262cda019c5e30f8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c1d2800116a600842ba854d068e059c38a86a30d3a3ba43e987d71a16181c401817b0baa01ac11b8ba70c6614fa022c7150e2e2b743508aa6807f00045a9871b0e321c542b087e50d16073c222845b18aa2dfa014c00116a6153400f8b89001e1c5c13b83a50aea289c50486a70d42368c774402780022d4c0dd8022803f0b6c007801f172e00fc0138ba10aba38ba013c03f004e0edc70c8b14804f00045a9854d007e007c5cb80271766003c27284d7008a2d440248029169a123c22e856306e6101c6d68dd502762c5403f80211ca901263c08d0b0c5a20042d48f0516ba2ec40b685670bb500a60008b5300521c6438a817b1a6608dc5d886ff1b09011600f8b97007e009c5d9800f00022d4c66c84850a6236cc2478bb1169a3c146888d32807f01f458a803f16fe007c5cb802717662be438d870f0e2a1c5c0228b33144a289c0248a1907d20fac1f38ba703d62ba430586091c6627e466c85610c7a2e843f48b5117622eb441686451e0a1cd43d987ff01ae111c23c8348809300fc03e8b15008a2ccc0008b5316fe155c016802717661c6c27284d70e2a0f942008e3703d638cc6758ba1100215cc6d48f050c661f945d8404596fe139426b809301a20fb420188cc807f2dfc01f8ba10762008a01fcb7f007e0eac58a403f8b0e2dfc00f8b9700022d4c16784d705b2138c02d8ddd1b2e2d341338bb108da280a00fc0271766137416a82d909c6127c00f8b7f007e2d4424b84771a622d74147827315420eb41d78ba11a062c5201fc01f004e2ecc01f8e39174100fe0008b5316fe155c016800f0e321c542b986df075a0d743d28d5117622d34400825b01b233ac5fd8041006e111454f81d2803f009c01f85950b0e2e84022801f0772012200fc027007e16542c3804500ca2d7400f8049806a2c52022cbb317421b7c5ae849f09ba0b5416c84e316a2125c147847704e62abc086806f0e0500fe24f8027176600045a984dd09c601145d0854d009a3b9c3ff862d007e2d4424b85a91a622d7201fc027008a01340078065006a2c5400f864f16b9007e0008b5317662e842a68ee71002342c010817b046e200c14687ff0c5a15cc24f800f0092007c6f98b4d04d6118c01f868f19fa1c0c0ae82b6806b00d46ab404d808a0ecc5d040458e361c642ae80111a01009e01382db1249009e0078027174214e45cb85911c261c6c38c805b00222c542ae83af16fd009e2c880271c222c52013cde516a2003c29c8b9700022d4c01081bb008e0ee403a87570c5a009c36b859f0a6e2d7413589f2804f003c29c8b971bca2d440008b5300420ee40dd804700ea0a34401854d029a33e45ae400f80022d4c5b7807d162a06dc0078045004e01345d0854d00ce01e45c4838b1bca2e5c5a883b9008e013c781828d16ba200c6be85a70ae208245d64079800203fc5a9406780022d4c0268ba1008a009c03e8b1500ce33e407f8b8880cf01345d980670e0a2e845b7800116a601f458a81b716ba0c141f8878f0762342c5bf874300df118c5a64067809a2e84022802700fa2c540008b5301fe2e24674802716de00045a98b15036e14ac5ae404d808a009c5b7800116a601f458a81b7059e0b640268b9700ce2ecc0378bb104c21c1c11e86451506216c413807b07462d745bf8b890aba176a037c2ab00ce2ecc03e8b1516de01345cb800116a606dc010871b0e32156c037854308c216245c4881d16b901be0338bb300fa2c545b7804d172e0114013800116a605b45ae826f104e217411d83af169a118c5bf4067855601145b7800116a61c6c38c82cf05b2161421680790dde00742a18bb104c208f442c404d808a01345d986f508590136022800f16de00045a9807d162a06dc010804d0df62ec471a87810c5a0c145ae8589034d01361558b6f08920114013807d00021c6c38c82cf05b20bbc1308a8314e2216c137827116ba2d442c48cd90a862e242ae830e804f2dbc36b8027085a2ecc36e86e317620bbc5cb40278dae2dbc0008719059e1c5438b82d91742009c37382a7172e2ec436684cf0a6210aa022c04500ce2e24698806f1742013401382a709062e5a026c07d162a01bc5d0804502da019c5c485db00022d4c5b78021036e09ac0268bb10ace2dfc1d88d3108e2165416a87150e2e0b640578b510512013c24186bb0eb62e5c56d8ad90f5e1f8c154838d096902be6f28cd90e162652037c04502da019c5c485db0b2a003c5b7800116a601f458a81b700420b5416c855b0aba2ec45bf8e350f1234346dc8b970f9a33641444067855601140b6871b0e32019c5d0858900de150a033c37b008a2dbc0008b5300fa2c540db80210e32137416a871705b2138c1d2854d00ce2d44144804f01fe1d6436b8d0b19ba10940bd406780022d4c03e8b15008a0a0c15380fe808b09ac5b7800116a601f458a81b700420b5438b82d916ba0a1c1428de5171234dc3c787931a160a3471a85fd17622e5c212848702f6377c2a68ba0801f2dbc0008b5300fa2c540db802105aa1c5c16c800f04d601140338b5d050a046c0328b891a6e1e3c3c98d0b051a38d42fe8bb1172e377c21280af1741019e0078b6f00022d4c03e8b15036e1c6c38c84dd05aa1c5c02f806700c6067c0cc815b171200440378ba1074a289c4ff839713c901be5b7800116a601f458a81b7059e) (q (ReplayFast.packedGroup 6 0x1461878050809f0c3c027404d861e0132025c30f009501261878048808f0c3c0234045861e0112020c30f008100fe187803e806b0c3c01a4033861e00ca016c30f00590d5618787f2804f0c3c0134019861e00621a4c75502e5030e0618c5d187a06b45e54347835631921a0cc7318ba06bc61e432d86c23cbc61981b518a10c3e41e842110810c1632683f28603128469f42fd831e3032140cce9198d09f6140827d05bd08c6357823105110076383801d0e190026004800502450bbe188850d0e75019e157806682870c4c0a140d58a06035202cc55500b10b760008fae85b700c46e2417b8a3e05ea0f5c32d03d505b6004816c85ab0c7c1ba41fb855e07ea167c5ed1e7d0b360008b52811304b404440d385fe034a033c32500cd0aae1868a488553079c60b42538002094a146c51d05190a9e28e82fb064600a20e6c231039900a60148d3a851b059c3a0428389da24ca13dc3231d7d09e61a08522826713b4099427785320cda138c6f90de20992137cce5095109ae2768f7684b7140422140d7895e035a12cc4ed0a4509062768a14847f1414120423d8382358a11dc293057d08e6659876d05da083439842258a3a27b20f8c4ed095107ae311874483a7106c20f88d0836f107c0cfc4211115065620f8e1d133900a601487408327142406b417b8882044424b416d8026003405741678d861af4013414d8a1e189a099c2e71d120ce2086c50d09d61d3c74b410b8eda32cc11f40ff8eda32cc7be8cc50e4103ee27980e704b100a62c58ced0b8a00a206bc4eb0a4503561b480a70805033e3688acb0d9502be1558af680ff0aac689407b85560bf203cc2ab1e7901d6155862480e70aac6d5406f85560c02035c2ab0ec5019e155879c80a70aac27a405185560fe2027c2ab1ba5013615586aa80970aac78e404985563a6a023c2ab0c39011615586b880830aac764403f8556179201ac2ab0ce100ce1558ed6805b0aac67b402b855635d2014c2ab01f5009e155854280330aac00c400f808e0354085800e804711745f2402189da14341ad401f806e38f2007c0211b95000e16d80231742007c5c4800f09ba138c00180270dee1c040148493172e00fc1d18395162a00d45bf40278006008c5d0801f1712137438b84e3004e00ac0168b9707462c546e48a470962124c2558aec805b008c5d0800f003e2e24001802b0aba137438b84e31c362ecc0168b51093a11ec51e402b87262dfa013c00300462e8400f8b89001e137427180270b0a10b4015827b00821252013c00300462e8400f8b8909ba138c0138493093a00cc016ce05073e2c52013c00f003e2e240118ba10006009c5d9802d007e2e5c16a82d914761a84505828f0b1201062de8032807f2d445d982d505b2103c5ae828f04e6282a016c0270006008c5d0801f1712003c6da8b5d14761a8469b878f1a1600b41cd8b96805b000c0118ba1003e2e24016803384d20c3a016c00f00022d4c6d984c5176234cc5a6402b8e321c5c2c286ca804f007c5c4837d0007008c5d0801f1712003c38b800308e200a40138b5d0a82289c2518a2280531bdc3808bb308e62e5a013c2ab00462e840148bad0b06000c238801f1712003c0008b530e361c6438a8717109628945138d950a862ec42a2855d16fe009c3c78d3704d61a9c36a8bb28053007c015400380462e8400f8b89001e28740018bad0af200a43ec8795005a2d7402981930e2e1864513402d89ba138c6da849d092a1be42cf402981620dfc5ae80511b6a2d42001c2ab143a008c5d0801f1712003c0008b530e361c6426e871509c6160c4258a251b2a150c5d885450aba2dfc0998b4d004e1f4c0588b5d1b6a0b3424e80030b3d009e0168ceb1a16010432f817a8047007c5c484dd09c6008c5cb83a100522ecc2498473004e2872014c00f00022d4c01481af03762d743e88b14805300a45d6801f1712008c5cb83a1001e1c5c022859f16ba12b4298803f0d9e09ac13d8033090100fe00f8b8900522eb40118b97074200045a9857509ba138c2388495016234e401f8021162901161d0857500022d4c2a686d70de6169c5d888010ffe342c6ae8d3317e610545a68b51168e036413d805d0f1a048c5ae84710fa23ba458a4029803e2e240118b97074215d4007800116a61c6426e871709c600a45ae858f008a337413c87d10de61b5458a8bb108e206ec7748da10ff9011600f8b8900462e5c1d084dd09c62ecc249847305b62872014c3a100022d4c2a681af00a600a45d98ee71b4215f2014c05300022d4c0d783a10aea15342c584ad0dae05340ca87ff04d6357420440238046003c01486f90b3e2d74013801f171215d40008b5300420e9425685310b162eb401f8dbd1dd100fe0008b530e361c543e987d71a16200c3f5806b039e18cc31a8605174d00a6013801f171213742718bb300fa2c541d2802916a2127423d8a1c8053007c5c4807d162a0e940008b5300422ecc01385750a9a16641a381670e2a1c5c0148b5d0092363c03586d706aa0114319826b007e34dc2408ba70f1e1e5434f869b1a1614bc56e85d50fd501261d2804b00022d4c01085750ffe200c3168d5d051a102c774807308e202e43fd8b46808b007c5c483a500022d4c01085750a9a1c5c022804d0d4601247748d5f1ab10136240869f155101260e7859906aa) (ReplayFast.packedGroup 6 0x2a2c210800d000a017402a805f02c601ec15e80c3095501ee07e84b903c100460b1851f02aa01ec300801080f72a2c074836b060604b416640119516058c0aa8303025a088454581630a3e053c0aa80a90a0604b4008807b0006123c03983df0959123e210816302aa053c008807b00aa017c24784ab8836226a247c32d01861c0437b849884af229c44c82e5114901ee55981630a3e2a2c074836b010a12f424c84951bb61adc271807a80232a2c074816306d6147c0a78085060612cc54580e902c60dac28f814f010a05545dc8303025a095c008843f0e4a127436084cf0576330a081c103071501a60f38407080a138424a849d1aca2f0c03442d982c6147c0ad82d309890b3603084b500561c92110c1db08cd02c61668b3316ba2e245d080250162357c3f54011815204b40088499092a0b64271848f0bfe0d9c7aa40118152140c096822108fa118416c86c9002217fc1b3840485b32ee418184cf0576098416c84aa844312742708221080d095e54580a90a0604b400184c9096212520d1c4c504ba095c0d184bd0932125420484e10bda101a0d1c07d00d23ae40d185890e09131611081ee896f19ec66744b586d62a2c0548503060604b4030807300560f7c23381ef0bfe17b40138381000612b2259c2211af501ee2558303025a3b1c03d837f0cfe34d2258c4e1095b100c746840689570b5c0bb82218bf20882251c07d00d1123e11486c900f5114e32c845288cf00047cf40a585a63d0c110409f813e02921d2c439074a119a242c2b50195120674b89a887cb0ad4386435989a611041ac43c39a3a00c41ea437f8b5e16d40134285840e0af414240858656021213fc303025a044408b8151029e010413f802b013e3eaa0bdc4390cd629dc28f8303025a36740bd811702a2053c020802b08c6027c0488e4d1d610a2e103828a869b0dfc1a643af95160f940e780fd1a3a00c401e8207057a030c1e18c691e0230f2119c1c302aa2a2c05485030a3e0c0c09683af0882036c119817b08c2125416f85910002009c2ff81ee875f2a2c1f281cf01fa3474018803d040e0af406183c318d22f2c6388c3d075e3c0223dc4e108823474201447986be3404682853d0a621a4c15a870488ef2a2c054851f060604b422080db0cd60b7c239800103dd115e1af8a6308ad11ce2ff85ed0812125c21f84698d26118a232c5310d25118e15a870688c33b4c167445f887201bc204836f1ac1116e08b814f008211660158dee818b147c0bd84971a3a3d52024c4ff08720c0c0968061018a023427387190002000c6bd84b9070201242e340a5814a01020b9c31102e60ce4170841f1535077624e81dd0929115e70380fc83bb127c34b81dc8897027c2254451885225921f7ce851d720fba227c8db11be237445a8361117d0d7e006800501f90136026861f06bd004e00980db1c9111367b88a6e8897029400c444989de1d4a212c43d0849111e170826a82730bac09c41bd8b420a8c3764103837a040a0f1c1db03c60b7a222c7191a4905de096830301522a2c16f817703dd0dee1b284bf06f505b61178052822b0dac17f8229055e3a4408a816d00e6014c38f4275844e09d218ec365098e32fa067c725019d099e1338720831b26ac210888682570c74095871314de02d40e08e3f0d2e0632221c71f003109ae18887731d25037e06f826a88570c441718f86866f39bc67280d684d7018c09142598f721fb4411833704b21ba4135442581d621121c7c591071d10560b383a2881f1a043be438f99e60e3c03083f2839b1c142d881cd004d102e03787050b6221ac01344098d6e1ab401343f9887e21ba1f8c227052e146a1d0cf4b087214841f983a1092d0fb636381ea87d71b6c39043e989b2038a1f3c51f0082056a1dcc5eb02c50ec605080a700310c9e27f8117008200b419343ad87e60784030808d00a603121d2c38303c10e5627f843907290e6621c84ff07321a1c0c080f3183a373423643a38a3a10e419780411e96056c53583a1893a12e470743998a0a10e434380f3072b12e4234438d888204440748e1684df13b413787da86db0f74013433d999a0a8454c432786da3b4207dc65d01f5087e114821e81f30d9419e86511ece13542e780f91a8d099e32887230b9e3d9a12fc65908a1078628f8e7c815b0bd46b5408580a6056a01cc015007100ee60e80f305fe1e9c0f0825e807300e40ae887e807300e443a8039084200ea01cc38d183a0bfc079812d072a0a9415f87bb0f7e32cc3db83270452005444484ed04d612a432888871d22099c28f89cd087200041298039010a29440f080ac802b108400a43959a820e4e446842113690e3660e80f304520bfc1ca838d08420e4a1cac2ff045203cc60e838d111d0e4e00a88e2871b06043438f40871731cc5ee81b118c90dfe1bf8c830732323a1bfc3b1074a31f21bec4ff005a11b219ec4fb0c4232e4072882d067a37fa1bdc5b707b10a6e14d829712c10dd64b58293130d0dce3cf8a9715ce197c579436189da39cc733435d86220b9c07b84ed066e1b8c3748e6d197500a619182fb0a0200a2139cc6304e630ba187c03d138d06ae0d58c4c80530c3c01442a7861e0a9a146c30f0519059e187816680ff0c3c03f435b861e313a039c30f00e501be187806e80d70c3c0354067861e019a029c30f00a5))) (q (ReplayFast.packedGroup 6 0x1a418181cf0166318c30d81670a8a05fc6bd8c4d1e5201845ed8179191900f6210808d0016008c126860d111a1e0c72b86c7007a068a011c02302c5016628e87171cae02cc23e80888047002c011802b884203a2012c163001600942438e56804b040408b8119013e0444005832f084202340348717060604b409a81cf03ba03bc039802b0102095416f846704a22fc46388c4d1932009404e876100b1077615b803d18e104062108a8b01d102360ee816280f7089425d86b30a3a10e42498065025a1c5c27f84e7020229dc03d802d011a070c0b1407b860601ec0a341dd860e002a0bdc5c914c900f60bd803c814b14740968717087213fc2738a77038602340a783a303c20eb436180611a02109405241c387e609fc72b4049860610e4096804914c602340a7849d046a3b1c1f1403d807a25b20bdc03d12ee0a844af40239cae1b0c35e8d45065e1c5c0bd81c3004505de285833680630cbc28e89e10d8e273408c820f0061008e011817683470adc63c41a1865e17a42f9828c82f70cbc38b80b31cae351435e86c31dfa008c0e3817682e7107c4454155884221fa0a8c2af043d002e210800b01d3105c44140c589fe0e3440f8c1d013e0e9422540b18f063262052c51f00c2053c53b84ff097201246ce80bd010a00b41c68ed11b0e0e5203dc09f02c501a60348884807b0a6c1ba403184520a3a005c6010016058a011c5ff0bda009a008c35507a9003622c80188017004454580a90a061084181812d0a3e2734005800d004610e453b80eb08c2116c042815b05a20b4c6f7802d070a0e0c01884bb02f500c63188cef056e0d845788031185e30546318c71192e07cc13688ac80632bc4241846f1a5e02c4013855f06ae23a417288ea804700340058011139a02a42108023006200f4545835f1a0214f429886b708d100f62108031015200444e6800b001a008c545848308f100c621080a900222734005800d00462a2c28f84bd00f6036422d848b09223474018803d08c60a0405280c310e9029637e83d880f712f41c08a8b139a147c0548503060604b40ad82d308e603140f784890d5a1184013837f0ad20f92011c89100ba183422782b706c20c44034807b0046132203dc2b70c1a3264638878306ea230a034c4af1119008e24f848307760f0465e840506ae17e424d400d801600444e6851f151602a42818421025a2ee41b580e908b602140ad8cef05a60c246f78073070a0e0c0068ab3014a0ddc01385ed1eaa1182006cc0b00ba22442648c15177a32f4631827303e622b2005ca8b0152008c0aa8a8b001a004400580690152140c210805d1816224403d80d91a3a0542011c011001600340348a8b0152140c210849f09760174448807b00460546054848e80f7147c0ad8309177a1a5c23d849c80d32a2c05484bd02aa2a2c4e6851f097a192c72c80a9060604b403480d908b605441424069897a273428f80a906060d6424a836908e63d52006c00b0022273428f8a8b0152140c181836b01d2116c042815b05a602946f781a300e5002e00889cd084201a415b807b15e2002c638841b0919002e00189cd0a3e2a2c0548303085a002c0068005022e0f9c04282d30162068425140b183de17e40e9407b951602a403d80b102ab29dc075845b03c102c603d8011084227340348361151602a4181805d112202c406c845b1a3a00c41e840b18a3e07741ac8499087e11047d383c280f7004421089cd00d20d8424f84b900ba22441888cbd1e2e1fdc3aa861900f608540b9407b915627d445840698022147c54580a908420c0c5dc836b01d2116c04282d900ba22440bf8a8b0152004428f80e906d6116c0ad82d31bde01cc5dc89cd0a0601ec24f8495087e01a203dc011151605fc12e80a90a3e03a41b5845b02b60b4c6f7807306122ee44e68503177a1a5c1fc806880bb13b427588dc802318040b1801100ba01ec11980b109760aa412b40b18a3e2a2c05880a90a06055435b8d9d08f6125a12bc01100ba01ec11980611516108424f8ddd1a0a33e41968256846702c41c084bd02ab0554545817b08ae08cc0e1803d08ee03f20bdc51f0a0604b421c817b08c2117a119c1550a3e2a2c0548303025a115c0e181ef0bfe17b42398445004d01ee02e801102c6018454580b10a3e01ec001842d046634042c88a6a80f7147c0308a8b060601ec1198a7701d61df453580851b12191c2ff868d1af508ce1198a8a80f70e440aa8a8b0152140c181812d09720eec22b840303860ebc272878a80bb058c03d8003151602c40088303025a055402e803d0956115407e80db1b8d12ae18180a900222a2c058805d007a0d6428f807b00061084255842c86b3147c0f08359092912ae1af81e108ba123e0e985f908090d8646588c9118e22ec1b088b280bb2a2c05880110152140c181805d08aa115c22a851f038607bc23d85ff0bda102424e44558976078202ec51f00f6000c54580b10022017421681e1046708cc22b442d825a132422a82cd87be00b203dc163016200440aa807b0a3e2a2c0548303025a12f40f084991bb612543258ea908820d64142cec706fe0f0a03dc07b0163053c0b1407b8022058c1c88a8b015211c428f8155057a01ec22080db093a298c181812d039e070c14282df085a081c16e80b080f70e44545807b14ee0ebc4ea405d8022) (q (ReplayFast.packedGroup 6 0x99c4d140b19f1a02c44a7887912ba05440c6810706921fda083c4ed08523c5c0888955093e129c4ab8953007203e447840b1884221ec0588f210fed02c60a8818d055e3e3444884ed1e2e044424f8769110a16dc34081070e1102060cf8081084221f2040c21f05ce13b418580b100a20c1c0c6850901020a44046849f1a7d02060c6850906160b9c276833104f2086c2108769010203a2058c0b1044b108443c40b18616089414c8221045e09041728651093e02c448d422f82161a9c46740b1852202c43dc883119761a5c383422585ce0cc433987b910620884735810b043508862108890843f108443d420f8d8a1afc01981f683a3089c17487bb03a21e8c122406f8d6a34b4382861b0c3e01ba0e8c7110f721eec3d88cb303a107de2028d2306de0db20f9c1e7179907be31e80b283cf0e9c1d983b5179d07961b98c7883bb0c443fc40b7817202da0edc6a712ed074e17982f111dd06fe21a84528287050c3dc830d04ed03fe17980fe83670a644bb41b193361064444409b852623d204cc8f712fe039c4b040978136026404b88ee831f24ec0c7891a813721c404d8876835727047ab897882671ea40994197855a1ad469688550b96065a0bfc073028d047e11483290d6a34b408f82af1bf2186c30f840b098205fa0d4c68113910696067808b02de28141f941979dfa18ac2c782d4807f3a8428281970ac2013401f41a385c205d40df82c30485068673589e91f4227ba0c9c445008d05fe3858289050e16ac27440f785ce0c4428680f706ba09643dd883119660fac65d4119939a0464158828a824b0b8c4eb82c1024905ee7b98160827f0c946b541338626063c0fb412589ee026c3b8411d8842223a08dc4270852222a089c131048d013629d804c822312840c9403b85ae00ea056c31f0159042e005818c80ab01546eb410185e6042a077c4ed05ce09e2064c5d7026502c6186833a813f0ee40b2400d85c621da005c00b04260032048c4b91b39017e08c86c7074100467c9817a801b003410c800a801b1084088809f0842017c0e984b9001a031c6848fa914d5003604f805f012210846f38d4503a612e40648195139a1df4167816114ee34640068010812310847bf84b903a5017e04f8edb0842002c17b805d00be01a443a8091063e0d0c0778101139a142c29187ed1962107c11040918016108402f806900ba027c1f7841f03e5017e04f8edb0842002c17b820f0236044c18f86bb0122017c41581010161024608986bb00160c7c08d8421013e0bdc4e6816103a6008c25e809106d604fa089c4210226027a08dc4210016027c15881139efe12f40e941019b9e1f1c16e827d02323532077c60d111a1e0c63c82a310f502c60d28d1708ca1c1204fc4210222002c1a1809f0162087c07784b90b7e01f408140ef9db6002c19f80b1043e10841a1810100fa03bc0f381e51806049426d8d23004503be21c80d707960f1401188451ac20b6c0d140b1813e1084005834310ea02c426481a903ce079408983c901dd044e0f281e702060f1c077c405004502c6210806900160d0c0e980b1022603bc6318c71180606cc02b81a11925044e5ed8c63036231c2058c0690162318c638817f0355027e210809f02231804011409f8842002c13d80c906860cfc76d809f020201f40ee811100450406210820f00160bdc08081d3108e008a04fc421001609ec10780c906860cfc76d82f7022601f425e809f0b6a0f1401182cf06fe10240f7864b0932147c08e41138842002c13d820f01920bdc06181030002076c2af82df0226046c25e870708120b3c011409f8e1a035c04f856902263b1a110c8af0a32225210fc42110e907761c085af03b9083e20f88a283e723044738ecd11c902c6446860d016107be36087c083bb1adc2cb41b98c3606e2080c1030202030a0e7c219036d070e1b483d2834306842dc41b986460a320d4c0c304d2035a008c4990b2638ac008417d8e2e05f20d1ce2b093106861c085850931060e2688da682f73764601826482f314d42e0413f9bce3dfc0068498826b16444f1412580ae016c73e40b7816e243208dc0c305520d1204fc70b013e1c32089c649049e1a4a06bc34101ae06cc0dc8c3282070e2c0818bcb036a3172088c77d059e01ba080c221061d03be63181ab18e1035e1a38c50818b04c43c540c19aa6060a04fc5690811024625e812d0d76027c383870b14ee19b41bf8ec7045e024408d83831bb502460e3801907c20242052c4090e15027e35d809e81472ab406080fc813f1c1c385855b0d2614f41d484e90461024600c844b012102762698f32801b046c089800c811b19fc2d8870c8113133406b408182fe19fc2da8d3480f7196450a4061883e22da02cc77d024a211a024c51d07d900f627784eb13a100c609883508017002c0b2400d801a028c00c40259dfe2212011c41f082e234a005c16300160094018800b004a01ec0118e570d8e147419781a1049a04b438b843909fe139c53b81c3014a00f40548a8b08ba101201ec215009100c65dc8c1d00b20312012c163011a008c012800b0a3a1c5c09683f3034200f40188e5700c2132423e80810166016430d817b02ce139c15d817f1e8604fc1e640818a3a04b428180a908c210141b3816680c3002c011808d004a00f472b8031042a06a40d083f30842) (ReplayFast.packedGroup 6 0x40c16e81ff033a01d2057c23700ba00e40db8b27042e05940388067031a0efc0a9408f85fe1c14057808f030e1f0c661822d008e39ec36a41538162034a04fc3bd1362027c25082e703ba25c20a6c50905060efc29187f70eaa0afc491414b89a63a1a08ac23700ba05ac0db406784520cac09782ff022a1e6c033407382ba088a008c2ff017a02fc0398010827f248c49a8bc5126504ae4188e6b12e1046e49d8e6b1299037e08d898a811702f405f818700fd00e611b805d036e022c09f802b042a085c0b282ff00720aec6188471164e1b3c33a8c1d06560dac029807901be131c21b812b1935037e10a82ff18620dac029832b06ca037c0c1815a80f302841b582151df600cc31e807881bf0d9410a82ff186200e40a98e03058a037c31f83d2827f08dc02e81b7164e022c238813f0d9e04ac0a5413f846e01740db821702ca022c23884c3133e2e5c17f812f027e08041018c150826325a0a5c4c3133e326a095c97b03b626fa082c03902c9037e19582ff06d61e9c01d8c3100a6021406f821081a7142414185230fda20c4210810480f304ec06983cd1cf601e2094c0971105047e1b58164820b225c73588a6811708dc02e808b042e06da040c439025e13ec0be83dd010103e61ef83e6817730542088c8c811708dc02e818d0056021e03881648107107c21088e680e30cac1c6836b00a61c7c1f3405d810601741128007010e01c40db808b02c1023e29a85310da9022e238808b1a820864094408b82f60acc045831f0452086408f808f0fda04444d48885134e250c178812a811702ec08887ed196220c40a6890f1cd62462038c2b30a120c8c045817b018e3e540b080f9029a32c43f6811101ea1a0460e80f304ca01c40a5846b0352127c03e852302060a0a07ac4211109023e658808f04962242043c083010e01742388007036e086406380f50986267c60a80b7816e3972043c007044a017404381910fda041205dc0bb12210416238850902de065c0d584ed0a4610840824197922a07c448b4191996220c40a681a1123105be23887e702dd021e041832300ba11c41128007010e031c7ca80f9029a32c43f6811d09da12a40bbc421111905be06381210986267c6178c15016e3552043c1210fce130c4cf8c2f02c2021c6aa414d862a053443e40a595c60992045c2f50e2e022c05241298d020acc60e80f3025209941168c4519e214c436a870481eb0ab411487a702c102ee4b88f57135101760c68125010606dc003822500ba10840b7405d805637dc18c827b0a3a34ec0dc80f5084201a402e80ba82df0e5c44840bb81761dda0b3c5ab0c7e19042e68026824b001c08fc42110e503e6484887301720bf448740f589f61a241b7881901e60582067c4eb11f502b627784eb13b102960fd80170322065c26f827c8117351408f40878a0a0a9c26180c7016e3052041c163000f001c112407b897a0292003c007043d00a63f78110802301e4206400d89c213ec18e846c800f03e400680070016004417a8219019d001e01581b71cae02cc290802902ba004417a861b000e03d403d8421111a223c44281d302ed01ee72b80b30c36059c2f8858b0a420cbc38b812f024a020a003c0b30c360bd438b812f04520ab4056808b010e05bc1f9807b000d049627d85ef08721a241b78f6104aa11b207ac58b065e04bc0d240838e2e17bc35e816707be07dc34486170155001e00383208023073c07a819502ba0cbc13d852101060e3c15982f500a20234348867f0022049425f8c0501d1049626083d3069e0984138822b1ad103d62908083016603d4092821c833f24046738946824b0cbc059827b0a42020c1c786b11a360acc0ae82f500a2023430d86910cfe00441ad84c1186207dc66a8bff0609033e197812f0166395c77e858b038e033a006c00d02a903e607c800d024906060a78aea82a310cc480412582aa338c0ae8871024a240410c8cb711dd04962198870823739ac4b640f9801a00ac07c842110fe041e6fb81b681f300ac277842111220c6c30c876f106a20e43b68cb30f6e223c179872105e6142c277872f197a0326442849f083603e4440409f894226a2040c37106de105203dc20f1cad008e57580ed01c2378a006c42110f2087c210807b004600346dd824d0c020652006c30d1b76020404f818d0a1200342758885030230742e78093055621da04fc399013e13ac442409f861a142c006408180d20e64082400d801a34fa03dc023084236ec03d800b031a1424186888d111e002c082809e80f722a4446888f061a13b407b8331025e0ce4120807b11221efc32885210f6e12a40c6802b0102221204fc0ef054a21d2040c439103e3074423800314a1008e04080c90046253c04f84b7084e255204fc331126e027c1718cad12b9008e06480810c66041c210887b096e008a083c0c901020cc404f8421112221dc28682e304d503260408331020e21e443d888f061a13b43418e0101921efc43b88830f6e042c0888f311109041e21980818102041c4b489bb0162046c4ce4107823a041c43d8f731d4602c4786887110ee220c2e78124820f041c4a7830d08a218041318939089223ca083c3311ee60592058c5010c29020604082e709da02c44b4888b12b60544341830d031a1eec3df8509023610bc65987b71a7e26744c98111093e)))) (q (q (ReplayFast.packedGroup 6 0x223c75b84ed01ee208c43f815d196220c4439817108263aba005c0b1006a002a031c107005500d60158df702e5002e034800b00c6042c443887f10ee00ac68a888b006a030a034c00b10fe2214446806905c20a84275807480c7002c04f887e800f001c112401789d614341804007884201bc0318061002e001c03c831b1bea21c430c876f08360bac0158cbd106a22040db849f1966099c6fb888e80f301bc0318061002e01e4003408b920a1a144d3407990e20bac6fa8237004a221409b883b0ed6223c418802b06c637dc445406f8842018c0308017000e21fc03c806f10e101e603c8017000e018443f802b011a02dc44781ed0cf2223203cc063002e001c03080b710e200a4442406f8c320bba031c42100c6022c0308017000e01bc04680b700f203a405485f9110a3db4061408b802e057404540b782160232045c06100de023404585f91d42223a04fc1ed1119022e126808a811b21dc215887e8117105c46b406f80c2143400b800710fe111c445406382ba005a014c0290d090186000822080b3000448340518002022a023c00109de13ac4ee40178842005a01fc0011231005e439842110f20e5c005c8910003011c0058001164e001a005c017000300fc0058047036e0c1c0c685eb00a2047403c85b1000208dc07a80870be229342b64001808e002c197812d046e01640db80511f1a14d42d885f3010e2a2c2b68e5900010166085805900f203d202cc0470bd60472014c76d0051002e01f80470bd6002a026c93d19ce23da005c177023a3adc4178755011a002c0aa40478016058a01fc00b02c9005e0018060801706dc10c82170006087c02c800302ba02dc063800b04f6063417c8323002e04847ca808717f2303428180af1812027c0378109031e05d4490401780b2002c01f804d002e021a005c0630006011c005818d0176087a023c2170006087c02c815d01a6351406380b7168a2d0c210888f111a21cc43c887710fa0bb475b8319008d034e05d818c80b301640b08b271f1a02cc3078e570d2e08640038225084221f443a808f10ed016602c80639bee021a02cc16100b210844384059964e001c05d818d02ee001c21080630056223c44280590187106c44040bb82ee09bc08e40b1800621ea02dc5b706f60d9425f8425079e016c1d88d47059a2082057c6951cc2051a052cec50d0a297a047c133014901be06380b7123a254414a810906862fda026cd2d056218fc03740178646013413d8d2d002e0ac435a861b0c7a18fc26c81cd0e16023c78584c106f213a46a18adf06b5029614a8274813f049448581751211023e71882310d2600cc2b38182811b0a8415f408b938209bc4df408989e206fa000c00103c5021e01581b0809b14c402640138262004a033c2e902ea019a03ac50d00e901fe14f81a280f3075c08840778cbe2f1203ac31104f1019e14a824480c3108403040638d0a1db43f784af011203ea02ece6b0eca08ea023c227047900ee2918433015900e631f8210800706dc11b805d042e000c0b1402386b6120c1ec4011840e06642214003800608dc02e8011042a0652008c23700ba000c1098f310021000e0158011036e08dc02e8217023e01dc11b805d007200440db803b09f6085c340832b0006056c0b2881f09b23074783846d07fa1be4380836f0c8619d40234003836e08dc02e803900220cac340821700760abc08f800300ce008c091806300ea312c1b7816501e63c1c55a843b008e084203ac81f08d5019e01c8011036e08dc02e832b0d02085c01d82af023e000c50286f90cea019c625836f08ba2ad4023821100c601d2033c23700ba00e400881b700761c043408217055e047c0018dc506f60e2427d8165069a03cc492846d087a048c0318067065900ee10b81050d0201e410b811f0006014c01d407989f610f4076802300fe11b201dc4fb042e1a04195803b02b6207c26c80a480770cac3408217023e281401d8c4b00fe330c011801900c607e4108403b865613ec097816505fe3074079803b0e4a11b403c8f3280ff312c22e826480ef060402940038d020cac097851f0976103c011800300a603e42f74011802200aa03ac07f02c900761cf8c8a802308dc02e81b7042a00e410b80b1164e004414882af003a01f428385b702d601c41b5818d1f2e202c68c807700ce053404f80850036016c03a8c93035e318a03ac4d90b6e1bfc37c83c910de060c31e85970065007601c8011055e0a4411b805d036e085410b80b1164e04bc00e8003022a0bfc038836b031a13040a6809f17b601d464985b10b561bf41c3808b017501d60da81bb18c631341248204803b00e40088291046e01740db8215042e02c4195812f0b6e00740c6814d02ca0bfc281836b00ce0cb410382091bd207fc38f864307a61c9401983fd033a05fa033c32b025e094c7568da4803b085c0434011846e01740db82150072085c0588b2706560594038836b031a019c008871f003a01f468c85b7011e19fc0c380d7077e034a00ec23700ba00e40db80b1042e08540b2836b00221c7c033807105fe2c9c195812f015e000c260808d030e007406181ff0e4a01d40b3819d1d5500762608283124a0074328813e815f08dc02e8039036e085c10a816506d6004438f806700e20bfc593832b025e16dc047867f0cde011c32180af0066) (q (ReplayFast.packedGroup 6 0x1c40348028804702b4023800f00460e0419581790922278c2118091042a085c622801f0576032412d82650051008e1c083830a3e04bc38b81eb03961af42448dd70d2234ac01140398a420e3c0f5400f801e02b402380390d2202f47af4039842e0aec00780378116000a007c031015a011c319800f014e00dc423803d00ae005438e82b90c1a000405880891841003e02385b30b5a18cc195800f0e9a045c02081a7039200e2007c04701ae147c238832b0292056c0428f590882125425c803d00ae005438e82b91c52183400080b103122f2461d8c211852033c0074031815a011c06b851f0c6604bc00e80bb038612e41fa83fb007a015c38e80150572183400080b116d211fc018808481af147c195802f1b8a01540ad4027804e19f2069c015056d033e62d81ad179102b610b80c9015a00f2064cac9019206cc4c340c9854a0a744b640ad842e0aec1c8807d015a2f2a00bc15d164e005c1c9405d80b20634031805d00c102960528064803b0f5c00e80468007000c0fe40c38016018205ec02f00aa3d4205dc3d3069a011a05bc0a7076201ac09d8e148137026c04b409f889a1d9a044c05100c6039c033401780c200f4044801700b1024628f84b901221df409a81e0802f0c5c01e8051002e063441b809e802f0a5c1f8822705d61a8418b803d010e019c28b8739106a1e8c6598017199a011c2188056813f015c319802080af015c026809b810e026c13180508137021c6fb8cfa803b026c00e809f17a502c6031803f05460e4a056c06d007d0296031829f007d027e04d839d17b1026e00e83b307362f5200ec3b7076a007204cc075042e025e010803c811b005401e408b80ca0e4c01e82a101130054031400180020dca041c0010a4901e6000891280ef00044a2407580022562033c00113410196000898280c700044b34061800225ca02cc0011371015e00089b280a3000447f404d800226da023c001132100fe000892c807b0004444403b80ca015c1e940278e321c6c013402b83e6079c1db83ab18fd00a6000860d03c900960008778804300047cd400b86160bb419a81e909960742003c4a50fba0222001c1d90003000c21080b1084200ec0008007010e047441d80c8800f018c03c4001804a00f400380210a1a00ec27785230fda1fbc418876d1966002c01481cf0fb600040c6802b09f6040403b888c80030004735811b1d9621f2014c50d09de148c3f68831111e25e46738e6b0216252a005c50d09de148c3f787f70eaa1fb4418800b0002011c014820d0696013406f810a805326244bc829306950086012803d00f20164277806100a2073c014818d005610e425d84fb01fe1fbc0b44007807a00940058079007613bc1758075056200fc28685230fde1db465981391a52024c0728007039e008465c80970b9e19440418ce700ce2502041ccb3197219443b684ef0272002c04b8d2901ca024c4418067821e062c11c40078a1a001c4478ce700cd00fe012803d00f200ec03a84ef00c2073c014818d005610e425d84fb0cd603fc40d803e80eb13bc003807500a2143429187ef19661f6c446821300ef339c4a4405180a2042c0008891137e07144a6407589de001c030850d0a461fbc3b68139111e0254033c2131295018600089c0808f21fc11d887c807b01842868079007613bc29187ef0eda04e401e842919ce011c6fb82191281011e286800b039e027a01ec00b036e37dc10c8128807701e40038217016e002c0a84029800214244488ce712990096005802913b6001c01d850d0a461fbc3fb876d0eaa00f46948685011600941068f2d024e250c1098098807b002c014803b11f6002c4ed850d0a461fbc3b6810d011500ee014805900ee011c3ba882f000212044e040298056002c041850d011a00a405d803b05c2026c03a84211be900ee041850d0056023401480bb0016019c275803d1bea272c6fb8317015a00ec3f688311d01019e0158083011a00a428680bb0216140428685230fde1e8c00588f511ee23bc17d872b11da19440334029814a017405e802912e102f602e800b11e9029605280291e2604ac3f640a58a1a002c05287ed106239ac47a40a5801604444e888931bee00ea046c0830a1a023405280bb8216002c27785230fde1db46948685004a339c4a140a58016033c0468083005602dc03c8df702161434005800711f623f40cf80bb014a240a05dc50d0a461fc43a8800b0cba06f447640b7801621c2052c11902c1023604680830a1a0294014888512fe339c0e78942814b01e401581cf1bee002c04188710a1a002c04fc433033d0236198807880ef000403b40838056000403c8df7010501e60058164808f042c00580470002029444840598016016203bc029135101be195806b0336334c0b6828e80d3147c1938090806b02f438f4017908e07d43be400b8842001c005841f042e222a005c0010016224443f8311006a223c2768017021621dc0158e01111601a402d80c280d313b40008891016201dc4424017801600d444784ed0002224443f83110a1a02c42388017110a01a443b8e01111621d414f80ef1d161da42ee805b110501a6003821502e500d6000889110fe01a408588770056098c01a4069801621fc00b8ec3110900d668a888a802f000444880b106220b8400b400b80160004448888d0162) (ReplayFast.packedGroup 5 0x3c4075802d0436190401d8084801f01cc003c03d02ba026c032804d000e016401082151f1201d2004c0090079002e01f802300c5001e04b8017010e001c04680630e6600741c9800f00be018414b812f0e2e14842f783df0102013432d803d00ca009c202802f001601da007c08d00ce001c399801d0726013403182ed002e022c0328f0f105e1d544128075009208ec0304007807a1ccc00e8393009a1c44043800d031a019400a851105ce018c32d80270056019c261860d1e1e10d427884a5000e003c5c888230f6a02241a983db15e900ae01e8009010e13ec026803d001a009c1b28cab080202747b6808707be395c0268733003a0e4c006803d002a018c017838f005500be032808701520cf4028402b8e6600741c9803d00ca0054031865b0116021c03b800b00c21afc02786c50b660d6c794802f016e02aa013c733003a0e4c032801500c6196c04580870bf2179c2f88e5700ee013c061400d807a0034010401d803a00f400fc021001a058a00ec059003a2c9c04b401d80ea00f405c8097001a021c00e8601009a023403182ed1cae1a5c7c6806100ca050c01f401d80ee023403180971f1a02cc59380611cae183c03a8697011e00fa00cc7050e1612fc3494017807a003600b801905da02640438219003a057428182f9001a051c19f8093007e01dc03c81c102ea02d40ea809f0f2e1cb402c400d8432007417c8019046e021c28180af02ba026410b803f00ee01e40ba80b5001a0d0c00f80b10b6e016c3bd80a30ced007e5fe8ed9003d003604c801d02ba01e405a803f0032086403b817505f208dc0438503015e085c03e800d018e2ed200fcbbf17fa034400f8be6803b00fc00e80190432008e0ba8076803b005c00c821900a20bb404c8077012a1d9c0af8f2c801b003401f4019811a018a00bc0871bee0132003c0071cdd003e12f8f0e801b01b40234009883a011a002c9af007d000e01583d9008d000600b8165015a011c00b80370a4207ac7a3863300ae1c740468d89056e00e4045818d006a000c002836901aa0024270837d0001000e0568047002e00dc01c80031e521a447af4003815a011c00b80370c66015c38e808b0072148404682b703d63d1c6c48003006a00741f985030c460cac00c80e101b2341c0a3800d0596130c1088d19001d007601a818d017e053c029800106ca10f41be4001898600046358c6f08ea30a2007c6910039000e007801701162c9c15d8002801f003c1fb83ff015a011c097851f004616b41c08030804717c40138032801f085c0078023007200de01e80d3006d008e01182170c66015c38e80ad008e0aec0648165006a))) (q (ReplayFast.packedGroup 4 0x18f410885e70be219046f7805b003227346f4801b0386004c008806b07d1006e0ae8087001e08fc00382230012016c0008503028e0b1c16480150c8217c42f38019139a0614005801a803300f404182b50196030403d85071f2e35940ef815a8003057404385030012001c007823f028e0b241638015030a053c00e83690086035470483dd044607bc32082070be2000400c82b500f601740324001857a005c6c18ed1000100760a780870a06003c0a382c9000e057400e840309c2038c029821a803b021c405814f02ba140c0048007001e08fc0a382c9058e00541b38365007a088c10d85e7040e005c00c8083056a283200ace0b1e16052c20283690436004c0a780e300a5004e01e815b00d6371400e400f800e057411180870012003c1b283691b0203f409e80070a060574096809b00263c2c20384e504360cac062820102b5004e1b2836901fa037406d877b1b020d9c01e85e7002e005426e815702b2004c1028019003b020c2424019808a0a3a00ac03d028a2c540688b32801f03940438405001e00543bd835f03de0574043809b002e17c42e780070012190400180bb097a33cc29e859100320a440328059004a0c4419987bb0f321e8c01f806300fe01da00bc08b057a00a200ac15d010e003c281840307be136c20280070012) (q (ReplayFast.packedGroup 3 0x29c09d81850012140c005800f0b6e000c009801100aa082c10380bf017633cc2c8806f056a0012008c01302ba021c00382230016140c00480010276029c050821b001e16dc0018065164e0cac02e806b02b613640c18e15009618f40088cd28027001c0ae80870446002c2818009000204ec05380a10436003c2db800300ca2c9c1958141025a0d9c1fe805d0c86080c0c940038656147c25e83e70082021402a811307ea000a007c15d0136005a005c15d010e001c11181850012016c15e800b18790006000815d007a003c04582bd0199003e0438503001e051c1638001000e057410d82cb001208fc16480150446) (ReplayFast.packedGroup 1 0xf4001800100f1000e0a4801e800300340b2808d02ba0294043800702ba088c10d80010142))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22019 : (runProg 6 (evenMask 217) (s22019,get4 s22019 0) p22019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h39 h40 h64 h72 h76 h80 h84 h88 h103 h112 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22019 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3794,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1177 88),(R Z5342 u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1971 u104 104),Z7086,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2780⟩,⟨⟨Z194,(R (R (R Z4741 u12 12) u72 72) u76 76),Z194,Z194⟩,⟨Z1403,Z5613,Z1403,Z1403⟩,⟨Z2222,(R (R Z7753 u64 64) u128 128),Z2222,Z2222⟩,Z2988⟩,⟨⟨(R Z511 u76 76),(R (R Z4917 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1533 93),Z5980,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u109 Z2363 109),Z3098⟩,⟨⟨Z929,(R (R Z5006 u12 12) u76 76),Z929,Z929⟩,⟨Z1799,Z6576,Z1799,Z1799⟩,(R u49 Z2591 49),Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R Z5378 u84 84),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨(R u40 (R u39 Z2039 39) 40),Z7245,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,Z2820⟩,⟨⟨Z282,(R (R (R Z4794 u72 72) u84 84) u112 112),Z282,Z282⟩,⟨Z1426,Z5666,Z1426,Z1426⟩,⟨Z2243,(R (R Z7845 u64 64) u128 128),Z2243,Z2243⟩,Z3006⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4940 u12 12) u76 76) u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1582 93),Z6064,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u109 Z2424 109),(R Z3181 u64 64)⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5037 u12 12) u76 76) u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1826,(R (R Z6672 u64 64) u128 128),Z1826,Z1826⟩,Z2646,Z3542⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4102 u12 12) u76 76) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,(R (R Z5409 u84 84) u112 112),Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z7527,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u88 Z2879 88)⟩,⟨⟨(R Z347 u72 72),(R Z4845 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1474 29),Z5716,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2290 u76 76) u112 112),Z3041⟩,⟨⟨(R u80 Z711 80),(R (R Z4957 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6164,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R u113 Z2519 113),(R Z3260 u128 128)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5056 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,(R (R Z6805 u64 64) u128 128),Z1852,Z1852⟩,(R Z2680 u84 84),Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4515,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1355,(R Z5499 u112 112),Z1355,Z1355⟩,⟨Z2180,(R (R Z7604 u64 64) u128 128),Z2180,Z2180⟩,Z2967⟩,⟨⟨(R u65 Z447 65),(R (R Z4894 u72 72) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),Z5798,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2322 109),Z3061⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R Z4980 u12 12) u76 76),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨Z1736,Z6508,Z1736,Z1736⟩,(R u113 Z2553 113),Z3375⟩,⟨⟨Z1127,(R Z5184 u112 112),Z1127,Z1127⟩,⟨(R u109 Z1917 109),(R (R Z6880 u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2757,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1181 88),(R Z5353 u84 84),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1975,(R (R Z7094 u64 64) u128 128),Z1975,Z1975⟩,Z2784⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z4746 u12 12) u72 72) u76 76) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1409,Z5621,Z1409,Z1409⟩,⟨Z2229,(R (R Z7767 u64 64) u128 128),Z2229,Z2229⟩,Z2992⟩,⟨⟨Z531,(R (R (R Z4921 u12 12) u76 76) u84 84),Z531,Z531⟩,⟨Z1553,Z6004,Z1553,Z1553⟩,(R u45 Z2383 45),Z3102⟩,⟨⟨(R Z933 u84 84),(R (R Z5010 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z6600 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2605 113),Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1281 93),(R Z5383 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2045 40),Z7350,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R Z2834 u103 103)⟩,⟨⟨Z293,(R Z4811 u72 72),Z293,Z293⟩,⟨(R Z1438 u12 12),Z5671,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2248,(R (R Z7852 u64 64) u128 128),Z2248,Z2248⟩,Z3023⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4945 u12 12) u76 76) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1592 93),Z6080,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2499 49),(R Z3205 u128 128)⟩,⟨⟨Z988,(R (R Z5041 u12 12) u76 76),Z988,Z988⟩,⟨(R u40 Z1830 40),Z6692,(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2653,Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4253 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1335,(R Z5426 u112 112),Z1335,Z1335⟩,⟨Z2150,(R (R Z7538 u64 64) u128 128),Z2150,Z2150⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4857 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),(R Z5744 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2294 u76 76) u112 112),Z3045⟩,⟨⟨Z724,(R (R Z4963 u12 12) u76 76),Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6216,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2524 49),Z3318⟩,⟨⟨(R u93 Z1082 93),(R Z5110 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,Z6836,Z1859,Z1859⟩,(R u113 Z2719 113),Z3635⟩⟩,⟨⟨⟨Z139,Z4587,Z139,Z139⟩,⟨Z1359,(R Z5554 u112 112),Z1359,Z1359⟩,⟨Z2185,(R (R Z7696 u64 64) u128 128),Z2185,Z2185⟩,Z2972⟩,⟨⟨Z491,(R Z4901 u72 72),Z491,Z491⟩,⟨(R u29 Z1505 29),(R Z5845 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2329,Z3068⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4987 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,Z6524,Z1751,Z1751⟩,(R u113 Z2557 113),Z3427⟩,⟨⟨(R u88 Z1135 88),Z5223,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u40 Z1935 40),Z6954,(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z2764,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3845,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1200,(R Z5360 u84 84),Z1200,Z1200⟩,⟨(R u40 (R u39 Z1984 39) 40),(R (R Z7127 u64 64) u128 128),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,Z2792⟩,⟨⟨Z244,(R (R (R Z4750 u12 12) u72 72) u76 76),Z244,Z244⟩,⟨Z1413,Z5639,Z1413,Z1413⟩,⟨Z2235,(R (R Z7790 u64 64) u128 128),Z2235,Z2235⟩,Z2996⟩,⟨⟨Z551,(R (R Z4930 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1557 29),Z6020,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u45 (R u39 Z2393 39) 45),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z945,(R (R (R Z5016 u12 12) u76 76) u112 112),Z945,Z945⟩,⟨Z1818,Z6641,Z1818,Z1818⟩,(R u113 Z2615 113),Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),(R Z5387 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2049 40),Z7490,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R Z2839 u103 103)⟩,⟨⟨Z298,(R Z4823 u72 72),Z298,Z298⟩,⟨Z1446,(R Z5698 u112 112),Z1446,Z1446⟩,Z2259,Z3030⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4949 u12 12) u76 76) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z6096,Z1606,Z1606⟩,(R u113 Z2506 113),Z3209⟩,⟨⟨Z997,(R (R Z5045 u12 12) u76 76),Z997,Z997⟩,⟨Z1834,(R (R Z6708 u64 64) u128 128),Z1834,Z1834⟩,Z2665,Z3589⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4280 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1343,(R Z5459 u112 112),Z1343,Z1343⟩,⟨Z2157,(R (R Z7556 u64 64) u128 128),Z2157,Z2157⟩,Z2946⟩,⟨⟨(R u40 Z366 40),(R Z4864 u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u93 Z1489 93),Z5770,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2313 109),Z3049⟩,⟨⟨(R u80 Z756 80),(R (R Z4967 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6292 u64 64) u128 128),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2528 49),Z3333⟩,⟨⟨Z1102,Z5141,Z1102,Z1102⟩,⟨(R Z1866 u104 104),(R (R Z6847 u64 64) u128 128),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2736,Z3642⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4733 u12 12) u72 72) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1370,Z5595,Z1370,Z1370⟩,⟨Z2189,(R (R Z7717 u64 64) u128 128),Z2189,Z2189⟩,Z2978⟩,⟨⟨Z503,(R (R Z4907 u12 12) u76 76),Z503,Z503⟩,⟨(R u29 Z1509 29),(R Z5864 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u45 Z2335 45),Z3081⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4995 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z6536,Z1756,Z1756⟩,(R u49 Z2576 49),Z3455⟩,⟨⟨Z1148,Z5276,Z1148,Z1148⟩,⟨Z1943,(R (R Z7021 u64 64) u128 128),Z1943,Z1943⟩,Z2772,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1242 88),(R Z5373 u84 84),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u40 (R u39 Z2034 39) 40),Z7204,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,(R u39 Z2807 39)⟩,⟨⟨Z263,(R (R Z4788 u72 72) u84 84),Z263,Z263⟩,⟨Z1418,(R Z5645 u112 112),Z1418,Z1418⟩,⟨Z2239,(R (R Z7831 u64 64) u128 128),Z2239,Z2239⟩,Z3000⟩,⟨⟨Z557,(R (R Z4936 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1567 29),Z6036,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u45 (R u39 Z2397 39) 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z979,(R (R Z5020 u12 12) u76 76),Z979,Z979⟩,⟨Z1822,Z6656,Z1822,Z1822⟩,Z2628,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1316,(R (R Z5403 u84 84) u112 112),Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z7515,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u40 Z2846 40)⟩,⟨⟨(R u39 Z310 39),(R Z4836 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5710,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,Z2270,Z3034⟩,⟨⟨(R Z695 u16 16),(R (R Z4953 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6148,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2510 113),(R Z3234 u64 64)⟩,⟨⟨Z1004,(R (R (R Z5050 u12 12) u76 76) u112 112),Z1004,Z1004⟩,⟨Z1838,Z6742,Z1838,Z1838⟩,(R Z2676 u84 84),Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4430,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1348,Z5472,Z1348,Z1348⟩,⟨Z2175,(R (R Z7565 u64 64) u128 128),Z2175,Z2175⟩,Z2958⟩,⟨⟨(R u65 Z434 65),(R Z4875 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),Z5786,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2318 109),Z3054⟩,⟨⟨(R u80 Z760 80),(R (R (R Z4974 u12 12) u76 76) u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1730,Z6432,Z1730,Z1730⟩,(R u113 Z2549 113),Z3352⟩,⟨⟨(R Z1119 u24 24),Z5174,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1870 u104 104),Z6863,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2749,Z3651⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z4737 u12 12) u72 72) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1395,Z5604,Z1395,Z1395⟩,⟨Z2205,(R (R Z7731 u64 64) u128 128),Z2205,Z2205⟩,Z2984⟩,⟨⟨(R Z507 u76 76),(R (R Z4911 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1529 93),(R (R Z5950 u64 64) u128 128),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u45 Z2339 45),Z3088⟩,⟨⟨Z906,(R (R Z5000 u12 12) u76 76),Z906,Z906⟩,⟨Z1763,Z6556,Z1763,Z1763⟩,(R u49 Z2587 49),Z3462⟩,⟨⟨(R Z1171 u24 24),(R Z5317 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1967,(R (R Z7067 u64 64) u128 128),Z1967,Z1967⟩,Z2776,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1178 88),(R Z5345 u84 84),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1972 u104 104),Z7088,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2781⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1406,Z5614,Z1406,Z1406⟩,⟨Z2223,(R (R Z7758 u64 64) u128 128),Z2223,Z2223⟩,Z2989⟩,⟨⟨Z512,(R (R Z4918 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1534 93),Z5988,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u109 Z2364 109),(R Z3099 u128 128)⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5007 u12 12) u76 76) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1800,Z6580,Z1800,Z1800⟩,(R u113 Z2602 113),Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R Z5379 u84 84),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨(R u40 (R u39 Z2040 39) 40),(R (R Z7247 u64 64) u128 128),(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,Z2822⟩,⟨⟨Z283,(R (R Z4795 u72 72) u84 84),Z283,Z283⟩,⟨Z1428,Z5668,Z1428,Z1428⟩,⟨Z2244,(R (R Z7847 u64 64) u128 128),Z2244,Z2244⟩,Z3009⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4941 u12 12) u76 76) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1583 93),Z6068,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2458 u16 16) u64 64),(R Z3182 u64 64)⟩,⟨⟨(R Z984 u84 84),(R (R Z5038 u12 12) u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1827,Z6676,Z1827,Z1827⟩,Z2649,Z3564⟩⟩,⟨⟨⟨Z87,(R (R (R Z4104 u12 12) u76 76) u112 112),Z87,Z87⟩,⟨Z1328,(R (R Z5411 u84 84) u112 112),Z1328,Z1328⟩,⟨Z2133,(R (R Z7530 u64 64) u128 128),Z2133,Z2133⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4846 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1477 29),Z5721,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2291 u76 76) u112 112),Z3042⟩,⟨⟨(R u80 Z712 80),(R (R Z4959 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z6165 u64 64) u128 128),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R u113 Z2521 113),(R Z3261 u128 128)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5083 u84 84) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z6807,Z1853,Z1853⟩,(R u49 Z2682 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4565,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1356,(R Z5501 u112 112),Z1356,Z1356⟩,⟨Z2182,(R (R Z7617 u64 64) u128 128),Z2182,Z2182⟩,Z2968⟩,⟨⟨Z455,(R (R Z4896 u72 72) u112 112),Z455,Z455⟩,⟨(R u29 Z1502 29),(R Z5808 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2323 109),Z3062⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R Z4981 u12 12) u76 76),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨Z1737,Z6512,Z1737,Z1737⟩,(R u113 Z2554 113),Z3392⟩,⟨⟨(R u88 Z1132 88),(R Z5186 u112 112),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1920 u103 103),(R (R Z6882 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2759,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1184 88),(R Z5357 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1976 u104 104),Z7096,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2785⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1410,(R Z5633 u112 112),Z1410,Z1410⟩,⟨Z2230,Z7776,Z2230,Z2230⟩,Z2993⟩,⟨⟨(R Z534 u12 12),(R (R Z4922 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1554 29),Z6008,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 (R u39 Z2384 39) 45),(R Z3103 u128 128)⟩,⟨⟨Z934,(R (R Z5011 u12 12) u76 76),Z934,Z934⟩,⟨(R Z1814 u103 103),Z6632,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2612 113),Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),(R Z5384 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2046 40),(R (R Z7352 u64 64) u128 128),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R Z2836 u103 103)⟩,⟨⟨(R Z294 u72 72),(R Z4813 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1439 u12 12),Z5689,(R Z1439 u12 12),(R Z1439 u12 12)⟩,Z2250,Z3026⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4946 u12 12) u76 76) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),Z6084,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2500 49),(R Z3206 u128 128)⟩,⟨⟨Z991,(R (R (R Z5042 u12 12) u76 76) u112 112),Z991,Z991⟩,⟨(R u40 Z1831 40),Z6696,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2659,Z3581⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4274 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1336,Z5433,Z1336,Z1336⟩,⟨Z2151,Z7548,Z2151,Z2151⟩,(R u113 Z2933 113)⟩,⟨⟨Z354,(R Z4858 u72 72),Z354,Z354⟩,⟨(R u93 Z1486 93),(R Z5746 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2301 45),Z3046⟩,⟨⟨(R Z747 u16 16),(R (R Z4964 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6220,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2525 49),Z3326⟩,⟨⟨(R u93 Z1083 93),Z5131,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,(R (R Z6838 u64 64) u128 128),Z1860,Z1860⟩,(R u113 Z2720 113),Z3637⟩⟩,⟨⟨⟨Z141,(R Z4604 u112 112),Z141,Z141⟩,⟨Z1360,(R Z5579 u112 112),Z1360,Z1360⟩,⟨Z2186,Z7702,Z2186,Z2186⟩,Z2973⟩,⟨⟨Z492,(R Z4902 u72 72),Z492,Z492⟩,⟨(R u29 Z1506 29),(R Z5854 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2330 45),Z3072⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4988 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1752,Z6528,Z1752,Z1752⟩,(R u113 Z2558 113),Z3451⟩,⟨⟨(R u88 Z1137 88),(R Z5230 u112 112),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u40 Z1936 40),Z6990,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2769,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1229 88),(R Z5363 u84 84),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u40 (R u39 Z1987 39) 40),(R (R Z7136 u64 64) u128 128),(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,(R u39 Z2795 39)⟩,⟨⟨Z247,(R Z4761 u72 72),Z247,Z247⟩,⟨Z1414,Z5641,Z1414,Z1414⟩,⟨Z2236,(R (R Z7822 u64 64) u128 128),Z2236,Z2236⟩,Z2997⟩,⟨⟨Z554,(R (R (R Z4932 u12 12) u76 76) u112 112),Z554,Z554⟩,⟨(R u29 Z1564 29),Z6024,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u45 Z2394 45),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z959,(R (R Z5017 u12 12) u76 76),Z959,Z959⟩,⟨(R u40 Z1819 40),Z6644,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u113 Z2616 113),Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1299 93),(R Z5388 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2050 40),(R (R Z7500 u64 64) u128 128),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2840⟩,⟨⟨(R Z299 u72 72),(R Z4827 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1452,(R Z5699 u112 112),Z1452,Z1452⟩,(R Z2266 u12 12),Z3031⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4950 u12 12) u76 76) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6100 u64 64) u128 128),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2507 113),Z3211⟩,⟨⟨Z998,(R (R (R Z5047 u12 12) u76 76) u112 112),Z998,Z998⟩,⟨(R u40 Z1835 40),(R (R Z6712 u64 64) u128 128),(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2666,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4288 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1344,Z5460,Z1344,Z1344⟩,⟨Z2159,(R (R Z7560 u64 64) u128 128),Z2159,Z2159⟩,Z2947⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4872 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1490 93),Z5773,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2314 109),Z3050⟩,⟨⟨(R u80 Z757 80),(R (R Z4969 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1712,(R (R Z6400 u64 64) u128 128),Z1712,Z1712⟩,(R u49 Z2530 49),Z3337⟩,⟨⟨Z1114,Z5153,Z1114,Z1114⟩,⟨(R Z1867 u104 104),Z6849,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2742,Z3644⟩⟩,⟨⟨⟨Z164,(R (R (R Z4734 u12 12) u72 72) u76 76),Z164,Z164⟩,⟨Z1380,Z5596,Z1380,Z1380⟩,⟨Z2197,(R (R Z7722 u64 64) u128 128),Z2197,Z2197⟩,Z2979⟩,⟨⟨Z504,(R (R Z4908 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1510 29),(R Z5866 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u45 Z2336 45),Z3082⟩,⟨⟨Z883,(R (R (R Z4997 u12 12) u76 76) u112 112),Z883,Z883⟩,⟨Z1760,Z6544,Z1760,Z1760⟩,(R u49 Z2577 49),Z3456⟩,⟨⟨Z1167,(R Z5280 u112 112),Z1167,Z1167⟩,⟨Z1956,Z7039,Z1956,Z1956⟩,Z2773,Z3762⟩⟩⟩,⟨⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z5375 u84 84),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R u40 (R u39 Z2035 39) 40),Z7210,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,Z2815⟩,⟨⟨Z267,(R (R Z4789 u72 72) u84 84),Z267,Z267⟩,⟨Z1420,Z5648,Z1420,Z1420⟩,⟨Z2240,(R (R Z7832 u64 64) u128 128),Z2240,Z2240⟩,Z3002⟩,⟨⟨Z558,(R (R (R Z4937 u12 12) u76 76) u84 84),Z558,Z558⟩,⟨(R u29 Z1568 29),Z6040,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u45 Z2398 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z980,(R (R (R Z5024 u12 12) u76 76) u112 112),Z980,Z980⟩,⟨(R u40 Z1823 40),Z6660,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2640,Z3531⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1321,(R Z5405 u84 84),Z1321,Z1321⟩,⟨(R u109 Z2115 109),Z7519,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u40 Z2852 40)⟩,⟨⟨(R u39 Z320 39),(R Z4838 u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5713,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,Z2271,Z3035⟩,⟨⟨(R u80 Z708 80),(R (R Z4954 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6152,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2511 113),(R Z3235 u64 64)⟩,⟨⟨Z1005,(R (R Z5052 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1846,(R (R Z6778 u64 64) u128 128),Z1846,Z1846⟩,(R Z2677 u84 84),Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4458,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1349,Z5477,Z1349,Z1349⟩,⟨Z2176,Z7585,Z2176,Z2176⟩,Z2959⟩,⟨⟨(R u65 Z440 65),(R Z4886 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1497 93),Z5787,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2319 109),Z3055⟩,⟨⟨Z776,(R (R Z4975 u12 12) u76 76),Z776,Z776⟩,⟨Z1733,Z6436,Z1733,Z1733⟩,(R u113 Z2550 113),Z3355⟩,⟨⟨(R u88 Z1122 88),Z5176,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1871,(R (R Z6868 u64 64) u128 128),Z1871,Z1871⟩,Z2750,Z3697⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4738 u12 12) u72 72) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1396,Z5608,Z1396,Z1396⟩,⟨Z2209,(R (R Z7732 u64 64) u128 128),Z2209,Z2209⟩,Z2985⟩,⟨⟨(R Z508 u76 76),(R (R Z4914 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1530 93),Z5956,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u109 Z2360 109),Z3092⟩,⟨⟨Z907,(R (R Z5001 u12 12) u76 76),Z907,Z907⟩,⟨Z1765,Z6560,Z1765,Z1765⟩,(R u49 Z2588 49),Z3464⟩,⟨⟨(R Z1172 u24 24),(R Z5318 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1968,Z7082,Z1968,Z1968⟩,Z2777,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1179 88),(R (R Z5347 u84 84) u112 112),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1973 u104 104),Z7089,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2782⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1407,Z5615,Z1407,Z1407⟩,⟨Z2224,(R (R Z7762 u64 64) u128 128),Z2224,Z2224⟩,Z2990⟩,⟨⟨Z525,(R (R Z4919 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1535 93),Z5992,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u109 Z2365 109),(R Z3100 u128 128)⟩,⟨⟨(R Z931 u84 84),(R (R Z5008 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1811,Z6584,Z1811,Z1811⟩,(R u113 Z2603 113),Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,(R Z5380 u84 84),Z1254,Z1254⟩,⟨(R u40 Z2041 40),Z7250,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2828⟩,⟨⟨Z290,(R (R Z4797 u72 72) u84 84),Z290,Z290⟩,⟨Z1431,Z5669,Z1431,Z1431⟩,⟨Z2245,(R (R Z7848 u64 64) u128 128),Z2245,Z2245⟩,Z3012⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4942 u12 12) u76 76) u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1590 93),Z6074,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2492 49),Z3183⟩,⟨⟨(R Z985 u84 84),(R (R Z5039 u12 12) u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1828,Z6680,Z1828,Z1828⟩,Z2651,Z3566⟩⟩,⟨⟨⟨Z88,(R Z4172 u112 112),Z88,Z88⟩,⟨Z1329,(R Z5412 u84 84),Z1329,Z1329⟩,⟨Z2136,Z7532,Z2136,Z2136⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4850 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1483 29),Z5734,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R Z2292 u76 76),Z3043⟩,⟨⟨Z714,(R (R (R Z4961 u12 12) u76 76) u112 112),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6167 u64 64) u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2522,Z3263⟩,⟨⟨(R u93 Z1076 93),(R Z5084 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z6812,Z1854,Z1854⟩,(R u113 Z2708 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4567,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1357,(R Z5502 u112 112),Z1357,Z1357⟩,⟨Z2183,(R (R Z7622 u64 64) u128 128),Z2183,Z2183⟩,Z2969⟩,⟨⟨Z459,(R Z4898 u72 72),Z459,Z459⟩,⟨(R u29 Z1503 29),Z5811,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2325 109),Z3066⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R Z4982 u12 12) u76 76),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨Z1749,Z6516,Z1749,Z1749⟩,(R u113 Z2555 113),Z3393⟩,⟨⟨(R u88 Z1133 88),(R Z5198 u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1924,Z6887,Z1924,Z1924⟩,Z2762,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1190,(R (R Z5358 u84 84) u112 112),Z1190,Z1190⟩,⟨(R u40 (R u39 Z1980 39) 40),(R (R Z7106 u64 64) u128 128),(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,Z2786⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4748 u12 12) u72 72) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,Z5634,Z1411,Z1411⟩,⟨Z2232,(R (R Z7781 u64 64) u128 128),Z2232,Z2232⟩,Z2994⟩,⟨⟨(R Z536 u12 12),(R (R Z4923 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),Z6012,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u45 Z2385 45),(R Z3104 u128 128)⟩,⟨⟨Z936,(R (R Z5012 u12 12) u76 76),Z936,Z936⟩,⟨Z1815,Z6636,Z1815,Z1815⟩,(R u113 Z2613 113),Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),(R (R Z5385 u84 84) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2047 40),(R (R Z7361 u64 64) u128 128),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R Z2837 u103 103)⟩,⟨⟨(R Z296 u72 72),(R Z4814 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1440,(R Z5693 u112 112),Z1440,Z1440⟩,Z2253,Z3028⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z4947 u12 12) u76 76) u84 84) u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),Z6088,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2502 49),(R Z3207 u128 128)⟩,⟨⟨Z992,(R (R Z5043 u12 12) u76 76),Z992,Z992⟩,⟨Z1832,(R (R Z6700 u64 64) u128 128),Z1832,Z1832⟩,Z2660,Z3582⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4276 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1341,(R Z5438 u112 112),Z1341,Z1341⟩,⟨Z2152,(R (R Z7551 u64 64) u128 128),Z2152,Z2152⟩,(R u113 Z2934 113)⟩,⟨⟨(R u40 Z357 40),(R Z4859 u72 72),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u93 Z1487 93),Z5757,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2302 45),Z3047⟩,⟨⟨(R Z748 u16 16),(R (R Z4965 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6232 u64 64) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2526 49),Z3328⟩,⟨⟨Z1091,(R Z5133 u112 112),Z1091,Z1091⟩,⟨Z1864,Z6841,Z1864,Z1864⟩,Z2731,Z3639⟩⟩,⟨⟨⟨Z160,Z4608,Z160,Z160⟩,⟨Z1368,Z5588,Z1368,Z1368⟩,⟨Z2187,(R (R Z7704 u64 64) u128 128),Z2187,Z2187⟩,Z2975⟩,⟨⟨Z495,(R (R (R Z4905 u12 12) u76 76) u84 84),Z495,Z495⟩,⟨(R u29 Z1507 29),(R Z5856 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2332 45),(R Z3078 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4991 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,(R (R Z6530 u64 64) u128 128),Z1753,Z1753⟩,Z2574,Z3452⟩,⟨⟨Z1140,(R Z5253 u112 112),Z1140,Z1140⟩,⟨(R u40 Z1937 40),(R (R Z6991 u64 64) u128 128),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2770,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1231 88),(R (R Z5368 u84 84) u112 112),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u39 Z1996 39),(R (R Z7157 u64 64) u128 128),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2796⟩,⟨⟨Z261,(R Z4780 u72 72),Z261,Z261⟩,⟨Z1415,(R Z5643 u112 112),Z1415,Z1415⟩,⟨Z2237,(R (R Z7826 u64 64) u128 128),Z2237,Z2237⟩,Z2998⟩,⟨⟨Z555,(R (R Z4934 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1565 29),(R (R Z6028 u64 64) u128 128),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u45 Z2395 45),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z960,(R (R Z5018 u12 12) u76 76),Z960,Z960⟩,⟨Z1820,Z6648,Z1820,Z1820⟩,(R u113 Z2617 113),Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,(R Z5389 u84 84),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z7512,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2841⟩,⟨⟨Z308,(R Z4831 u72 72),Z308,Z308⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5701 u112 112),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R Z2267 u12 12),Z3032⟩,⟨⟨Z671,(R (R (R Z4951 u12 12) u76 76) u84 84),Z671,Z671⟩,⟨(R (R Z1628 u24 24) u64 64),Z6120,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2508 113),Z3228⟩,⟨⟨Z999,(R (R (R Z5048 u12 12) u76 76) u112 112),Z999,Z999⟩,⟨(R u40 Z1836 40),Z6734,(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2668,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4296 u84 84) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1345,Z5464,Z1345,Z1345⟩,⟨Z2166,Z7562,Z2166,Z2166⟩,Z2952⟩,⟨⟨(R u1 Z408 1),(R Z4873 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1492 93),Z5775,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2315 109),Z3051⟩,⟨⟨(R u80 Z758 80),(R (R Z4970 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1723,Z6412,Z1723,Z1723⟩,(R u49 Z2531 49),Z3339⟩,⟨⟨(R Z1116 u24 24),(R Z5160 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1868,Z6850,Z1868,Z1868⟩,Z2743,Z3647⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R (R Z4735 u12 12) u72 72) u76 76) u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1382,Z5598,Z1382,Z1382⟩,⟨Z2198,(R (R Z7726 u64 64) u128 128),Z2198,Z2198⟩,Z2982⟩,⟨⟨Z505,(R (R Z4909 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 Z1527 93),(R Z5867 u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u45 Z2337 45),Z3086⟩,⟨⟨Z894,(R (R Z4998 u12 12) u76 76),Z894,Z894⟩,⟨Z1761,Z6548,Z1761,Z1761⟩,(R u49 Z2578 49),Z3458⟩,⟨⟨(R Z1169 u24 24),(R Z5305 u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1957,Z7054,Z1957,Z1957⟩,Z2774,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R Z5376 u84 84),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R u40 (R u39 Z2037 39) 40),Z7211,(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,Z2817⟩,⟨⟨Z268,(R (R Z4790 u72 72) u84 84),Z268,Z268⟩,⟨Z1422,Z5653,Z1422,Z1422⟩,⟨Z2241,(R (R Z7841 u64 64) u128 128),Z2241,Z2241⟩,Z3003⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4938 u12 12) u76 76) u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1569 29),Z6052,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u109 Z2420 109),Z3158⟩,⟨⟨Z981,(R (R Z5025 u12 12) u76 76),Z981,Z981⟩,⟨(R u40 Z1824 40),Z6664,(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2642,Z3536⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3974 u12 12) u72 72) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1322,(R Z5407 u84 84),Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R (R Z7521 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u88 Z2870 88)⟩,⟨⟨Z340,(R Z4840 u72 72),Z340,Z340⟩,⟨(R (R Z1465 u76 76) u84 84),Z5714,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,Z2276,Z3037⟩,⟨⟨(R u80 Z709 80),(R (R Z4955 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6156,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2512 113),Z3237⟩,⟨⟨Z1009,(R (R Z5053 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1847,Z6793,Z1847,Z1847⟩,(R Z2678 u84 84),Z3617⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4474,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1353,Z5490,Z1353,Z1353⟩,⟨Z2177,(R (R Z7587 u64 64) u128 128),Z2177,Z2177⟩,Z2962⟩,⟨⟨(R u65 Z441 65),(R Z4887 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),Z5788,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2320 109),Z3056⟩,⟨⟨(R u80 Z806 80),(R (R Z4978 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1734,(R (R Z6448 u64 64) u128 128),Z1734,Z1734⟩,(R u113 Z2551 113),Z3357⟩,⟨⟨(R u88 Z1124 88),Z5177,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1905 109),(R (R Z6873 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2754,Z3710⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z4739 u12 12) u72 72) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1400,Z5610,Z1400,Z1400⟩,⟨Z2218,(R (R Z7740 u64 64) u128 128),Z2218,Z2218⟩,Z2986⟩,⟨⟨(R Z509 u76 76),(R (R Z4915 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1531 93),Z5960,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2361 109),Z3093⟩,⟨⟨Z908,(R (R Z5002 u12 12) u76 76),Z908,Z908⟩,⟨(R u39 Z1770 39),Z6564,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2589 49),Z3465⟩,⟨⟨(R Z1173 u24 24),(R Z5323 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1969,Z7084,Z1969,Z1969⟩,Z2778,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1180 88),(R Z5348 u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1974 u104 104),Z7091,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2783⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1408,Z5616,Z1408,Z1408⟩,⟨Z2225,(R (R Z7765 u64 64) u128 128),Z2225,Z2225⟩,Z2991⟩,⟨⟨Z530,(R (R Z4920 u12 12) u76 76),Z530,Z530⟩,⟨(R u93 Z1536 93),Z5996,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2382,(R Z3101 u128 128)⟩,⟨⟨(R Z932 u84 84),(R (R Z5009 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1812 u103 103),Z6588,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2604 113),Z3493⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),(R Z5381 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2044 40),(R (R Z7277 u64 64) u128 128),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2831⟩,⟨⟨Z291,(R (R Z4798 u72 72) u84 84),Z291,Z291⟩,⟨(R Z1437 u12 12),Z5670,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2247,(R (R Z7850 u64 64) u128 128),Z2247,Z2247⟩,Z3018⟩,⟨⟨Z564,(R (R (R Z4943 u12 12) u76 76) u84 84),Z564,Z564⟩,⟨(R u93 Z1591 93),Z6076,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2496 49),Z3202⟩,⟨⟨(R Z986 u84 84),(R (R Z5040 u12 12) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u40 Z1829 40),(R (R Z6688 u64 64) u128 128),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2652,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4236 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1330,(R Z5416 u84 84),Z1330,Z1330⟩,⟨Z2144,Z7535,Z2144,Z2144⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4856 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),(R Z5743 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2293 u76 76) u112 112),Z3044⟩,⟨⟨Z722,(R (R Z4962 u12 12) u76 76),Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6168 u64 64) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2523 49),Z3317⟩,⟨⟨(R u93 Z1077 93),(R Z5097 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,(R (R Z6817 u64 64) u128 128),Z1858,Z1858⟩,(R u113 Z2713 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4585,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1358,(R Z5537 u112 112),Z1358,Z1358⟩,⟨Z2184,Z7690,Z2184,Z2184⟩,Z2970⟩,⟨⟨Z478,(R Z4900 u72 72),Z478,Z478⟩,⟨(R u29 Z1504 29),(R Z5844 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2328 109),Z3067⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4986 u12 12) u76 76) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1750,Z6520,Z1750,Z1750⟩,(R u113 Z2556 113),Z3395⟩,⟨⟨(R u88 Z1134 88),(R (R Z5203 u84 84) u112 112),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u40 Z1925 40),Z6948,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2763,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,(R Z5359 u84 84),Z1193,Z1193⟩,⟨(R u40 (R u39 Z1983 39) 40),Z7122,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,Z2787⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1412,Z5636,Z1412,Z1412⟩,⟨Z2233,(R (R Z7786 u64 64) u128 128),Z2233,Z2233⟩,Z2995⟩,⟨⟨Z550,(R (R Z4925 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1556 29),Z6016,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u45 Z2386 45),Z3105⟩,⟨⟨Z941,(R (R Z5015 u12 12) u76 76),Z941,Z941⟩,⟨(R Z1817 u103 103),Z6640,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2614 113),Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1292 93),(R Z5386 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2048 40),(R (R Z7382 u64 64) u128 128),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R Z2838 u103 103)⟩,⟨⟨(R Z297 u72 72),(R Z4822 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1443,Z5695,Z1443,Z1443⟩,Z2254,Z3029⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4948 u12 12) u76 76) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),Z6092,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2505 49),(R Z3208 u128 128)⟩,⟨⟨Z993,(R (R Z5044 u12 12) u76 76),Z993,Z993⟩,⟨Z1833,Z6704,Z1833,Z1833⟩,Z2662,Z3585⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4277 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1342,Z5454,Z1342,Z1342⟩,⟨Z2156,Z7553,Z2156,Z2156⟩,Z2942⟩,⟨⟨(R u40 Z360 40),(R (R Z4863 u72 72) u112 112),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u93 Z1488 93),Z5760,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2312 45),Z3048⟩,⟨⟨(R u80 Z755 80),(R (R Z4966 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6276,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2527 49),Z3331⟩,⟨⟨Z1095,Z5138,Z1095,Z1095⟩,⟨(R Z1865 u104 104),Z6842,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2734,Z3641⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4696 u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1369,(R Z5593 u112 112),Z1369,Z1369⟩,⟨Z2188,Z7715,Z2188,Z2188⟩,Z2976⟩,⟨⟨Z502,(R (R Z4906 u12 12) u76 76),Z502,Z502⟩,⟨(R u29 Z1508 29),(R Z5863 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 Z2333 45),Z3080⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4992 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R (R Z6532 u64 64) u128 128),Z1755,Z1755⟩,Z2575,Z3454⟩,⟨⟨Z1146,Z5255,Z1146,Z1146⟩,⟨(R u40 Z1940 40),Z6994,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2771,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3850,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1236 88),(R Z5369 u84 84),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u40 (R u39 Z2032 39) 40),(R (R Z7166 u64 64) u128 128),(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,(R u39 Z2797 39)⟩,⟨⟨Z262,(R (R Z4787 u72 72) u84 84),Z262,Z262⟩,⟨Z1417,(R Z5644 u112 112),Z1417,Z1417⟩,⟨Z2238,(R (R Z7829 u64 64) u128 128),Z2238,Z2238⟩,Z2999⟩,⟨⟨Z556,(R (R Z4935 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1566 29),Z6032,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u45 (R u39 Z2396 39) 45),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z962,(R (R Z5019 u12 12) u76 76),Z962,Z962⟩,⟨Z1821,(R (R Z6652 u64 64) u128 128),Z1821,Z1821⟩,Z2626,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,(R Z5399 u84 84),Z1307,Z1307⟩,⟨Z2107,Z7513,Z2107,Z2107⟩,(R u40 Z2843 40)⟩,⟨⟨(R u39 Z309 39),(R Z4834 u72 72),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1462 u76 76),Z5708,(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R Z2268 u12 12),Z3033⟩,⟨⟨(R Z694 u16 16),(R (R Z4952 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6132,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2509 113),(R Z3233 u64 64)⟩,⟨⟨Z1003,(R (R (R Z5049 u12 12) u76 76) u112 112),Z1003,Z1003⟩,⟨(R u40 Z1837 40),Z6737,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2671,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4404 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1347,Z5469,Z1347,Z1347⟩,⟨Z2171,(R (R Z7563 u64 64) u128 128),Z2171,Z2171⟩,Z2953⟩,⟨⟨(R u1 Z421 1),(R Z4874 u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1493 93),Z5778,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2316 109),Z3052⟩,⟨⟨(R u80 Z759 80),(R (R Z4972 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1729,Z6428,Z1729,Z1729⟩,(R u49 Z2532 49),Z3351⟩,⟨⟨(R Z1117 u24 24),(R Z5173 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1869 u104 104),(R (R Z6855 u64 64) u128 128),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2748,Z3649⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4736 u12 12) u72 72) u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1394,(R Z5603 u112 112),Z1394,Z1394⟩,⟨Z2199,(R (R Z7729 u64 64) u128 128),Z2199,Z2199⟩,Z2983⟩,⟨⟨(R Z506 u76 76),(R (R Z4910 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1528 93),(R Z5868 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u45 Z2338 45),Z3087⟩,⟨⟨Z897,(R (R Z4999 u12 12) u76 76),Z897,Z897⟩,⟨Z1762,Z6552,Z1762,Z1762⟩,(R u49 Z2579 49),Z3460⟩,⟨⟨(R Z1170 u24 24),(R Z5306 u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1960,Z7057,Z1960,Z1960⟩,Z2775,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5377 u84 84) u112 112),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u40 (R u39 Z2038 39) 40),Z7239,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,Z2818⟩,⟨⟨Z281,(R (R Z4792 u72 72) u84 84),Z281,Z281⟩,⟨Z1424,(R Z5658 u112 112),Z1424,Z1424⟩,⟨Z2242,(R (R Z7842 u64 64) u128 128),Z2242,Z2242⟩,Z3005⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4939 u12 12) u76 76) u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1580 93),Z6060,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u109 Z2421 109),(R Z3180 u64 64)⟩,⟨⟨Z982,(R (R Z5036 u12 12) u76 76),Z982,Z982⟩,⟨(R u40 Z1825 40),Z6668,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2644,Z3540⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3976 u12 12) u72 72) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1323,(R (R Z5408 u84 84) u112 112),Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z7524,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u88 Z2873 88)⟩,⟨⟨Z343,(R Z4842 u72 72),Z343,Z343⟩,⟨(R u29 Z1468 29),Z5715,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2282,Z3038⟩,⟨⟨(R u80 Z710 80),(R (R Z4956 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6160,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,(R u113 Z2515 113),(R Z3259 u128 128)⟩,⟨⟨Z1042,(R (R Z5055 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1848,Z6795,Z1848,Z1848⟩,(R Z2679 u84 84),Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4513,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1354,Z5493,Z1354,Z1354⟩,⟨Z2178,(R (R Z7596 u64 64) u128 128),Z2178,Z2178⟩,Z2965⟩,⟨⟨(R u65 Z446 65),(R Z4888 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),(R Z5797 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2321 109),Z3060⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4979 u12 12) u76 76),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1735,Z6496,Z1735,Z1735⟩,(R u113 Z2552 113),Z3359⟩,⟨⟨(R u88 Z1125 88),(R Z5183 u112 112),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1906 109),(R (R Z6877 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2755,Z3715⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z4740 u12 12) u72 72) u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1402,Z5611,Z1402,Z1402⟩,⟨Z2219,Z7748,Z2219,Z2219⟩,Z2987⟩,⟨⟨Z510,(R (R (R Z4916 u12 12) u76 76) u112 112),Z510,Z510⟩,⟨(R u93 Z1532 93),Z5964,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2362 109),Z3094⟩,⟨⟨Z927,(R (R Z5005 u12 12) u76 76),Z927,Z927⟩,⟨Z1789,(R (R Z6568 u64 64) u128 128),Z1789,Z1789⟩,(R u49 Z2590 49),Z3467⟩,⟨⟨(R u88 Z1175 88),(R Z5330 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1970,Z7085,Z1970,Z1970⟩,Z2779,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22019 ok22019)
