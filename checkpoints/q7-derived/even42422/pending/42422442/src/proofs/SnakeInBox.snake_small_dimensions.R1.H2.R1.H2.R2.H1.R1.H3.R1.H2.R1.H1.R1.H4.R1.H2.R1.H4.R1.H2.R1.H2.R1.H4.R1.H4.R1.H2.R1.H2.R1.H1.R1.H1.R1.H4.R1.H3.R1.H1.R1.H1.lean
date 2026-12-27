import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s38929 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099734106302) (lf 9076870055333542608976) (lf 57349)) (node (lf 127005875314855) (lf 123155503644696) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325167) (lf 105564793733166) (lf 17114325167) (lf 17114325167)) (node (lf 1810525) (lf 1130537660042870852) (lf 1810525) (lf 1810525))) (node (node (lf 13758734477) (lf 3457325) (lf 13758734477) (lf 13758734477)) (node (lf 11745452175) (lf 105563585773596) (lf 11745452175) (lf 11745452175)) (node (lf 128107668906183) (lf 109963377180726) (lf 128107668906183) (lf 128107668906183)) (node (lf 942183) (lf 11140382752) (lf 942183) (lf 942183))) (node (node (lf 17044108140563) (lf 3490135) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 9298023791147809767454) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206733) (lf 117661435084876) (lf 15101206733) (lf 15101206733)) (node (lf 1049465172316979368) (lf 129757942218856) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 85835946946058649289785356) (lf 7526974227183351070744) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 499755) (lf 6641611587432091074604) (lf 499755) (lf 499755)) (node (lf 135804250415255) (lf 16375832692) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724936101521842143284) (lf 1071957873766367264) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 4630683653) (lf 1157564759124213952) (lf 4630683653) (lf 4630683653)) (node (lf 12416524455) (lf 6641584557038233780252) (lf 12416524455) (lf 12416524455)) (node (lf 46734412161093) (lf 117659421818926) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 1130534363923857512) (lf 16980353237) (lf 16980353237))) (node (node (lf 11745353871) (lf 3424567) (lf 11745353871) (lf 11745353871)) (node (lf 1433769) (lf 117658213859356) (lf 1433769) (lf 1433769)) (node (lf 1679437) (lf 138550679928886) (lf 1679437) (lf 1679437)) (node (lf 7315693605) (lf 127554355527716) (lf 7315693605) (lf 7315693605))) (node (node (lf 118209782161559) (lf 3514795) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 9371909846634584522782) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610181) (lf 138552693194836) (lf 64327403610181) (lf 64327403610181)) (node (lf 68726792233005) (lf 1044912086343483404) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86441664369572614550798358) (lf 92369177608216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2056383) (lf 7896026213243641315372) (lf 2056383) (lf 2056383)) (node (lf 53332287348809) (lf 1071941932995690510) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 1071975465952673824) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10134610055) (lf 3244303) (lf 10134610055) (lf 10134610055)) (node (lf 1053937981860438154) (lf 94568469331996) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1026937276964864197) (lf 105565196386356) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15101321431) (lf 114358605185036) (lf 15101321431) (lf 15101321431))) (node (node (lf 7748434236364146507923) (lf 3506497) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089971177462849682) (lf 9297915704756752678942) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 130306155323589) (lf 116561118134336) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986815079) (lf 118759604551736) (lf 7986815079) (lf 7986815079))) (node (node (lf 31337759301653) (lf 3482023) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 95668786282536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 1269883) (lf 134704738771141) (lf 134704738771141)) (node (lf 1957999) (lf 8781713106670514438158) (lf 1957999) (lf 1957999))) (node (node (lf 53328528777241) (lf 9371729699350954491928) (lf 53328528777241) (lf 53328528777241)) (node (lf 4094009373) (lf 9298077842039919706156) (lf 4094009373) (lf 4094009373)) (node (lf 119311307448473) (lf 1071941933532561430) (lf 119311307448473) (lf 119311307448473)) (node (lf 1144050110474928310) (lf 9445561719338782097446) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 24740957888523) (lf 3490079) (lf 24740957888523) (lf 24740957888523)) (node (lf 15906218149) (lf 7084360458003596869660) (lf 15906218149) (lf 15906218149)) (node (lf 1646665) (lf 9371909858729212428340) (lf 1646665) (lf 1646665)) (node (lf 106390194929469984315408416) (lf 108861583835156) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 99516339658901) (lf 3457357) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 6715425577628246376478) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449698375) (lf 112163608428616) (lf 7449698375) (lf 7449698375)) (node (lf 16577781927) (lf 118760544075846) (lf 16577781927) (lf 16577781927))) (node (node (lf 119309428007061) (lf 3473789) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974313) (lf 7896107275837910876200) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426915254295) (lf 12349300792) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986896979) (lf 972859988789952534) (lf 7986896979) (lf 7986896979))) (node (node (lf 125906229436549) (lf 105563317338136) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 9372080991117006307372) (lf 4362592287) (lf 4362592287)) (node (lf 104576584825608356753915930) (lf 1130511269750145062) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224653501) (lf 9445777902016500924472) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1106053) (lf 2105473) (lf 9076870059731589120088) (lf 1106053)) (node (lf 127005875298439) (lf 138548666662936) (lf 127005875298439) (lf 127005875298439)) (node (lf 70922862534689) (lf 7527172397661583638574) (lf 70922862534689) (lf 70922862534689)) (node (lf 6510321693) (lf 1071965573368102982) (lf 6510321693) (lf 6510321693))) (node (node (lf 112711552966797) (lf 3408175) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 109961632350236) (lf 16040452263) (lf 16040452263)) (node (lf 128107668971721) (lf 112162400469046) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925349) (lf 13959299104) (lf 1925349) (lf 1925349))) (node (node (lf 47832447000599) (lf 3293529) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796967) (lf 109961766567966) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 1671244) (lf 5839167571) (lf 5839167571)) (node (lf 7449976939) (lf 130857722298476) (lf 7449976939) (lf 7449976939))) (node (node (lf 85837127663780156267462668) (lf 85772107743256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516123) (lf 95669054717996) (lf 516123) (lf 516123)) (node (lf 135804653068487) (lf 16846340214) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461525) (lf 972885277557686304) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 15637749925) (lf 8264898035527627112476) (lf 15637749925) (lf 15637749925)) (node (lf 11953940561512800755716) (lf 1425454) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16980353181) (lf 1130537662727225452) (lf 16980353181) (lf 16980353181))) (node (node (lf 1712271) (lf 3211577) (lf 1712271) (lf 1712271)) (node (lf 1581229) (lf 1277980) (lf 1581229) (lf 1581229)) (node (lf 44535388872717) (lf 9372080996614564446262) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709733) (lf 140748495257636) (lf 15906709733) (lf 15906709733))) (node (node (lf 100615985488007) (lf 3228003) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669479) (lf 139648580960286) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 138552827412566) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127639757) (lf 8560117989505461846028) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 855771350710796430) (lf 7084324427007554584600) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1400987) (lf 9371765739143089799212) (lf 1400987) (lf 1400987)) (node (lf 48933972287513) (lf 1130522263658627092) (lf 48933972287513) (lf 48933972287513)) (node (lf 13798732086115580952630) (lf 1099008059235991584) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 13355901063) (lf 3408153) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 6641611578635998052380) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026937276964839556) (lf 109963242962996) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 14967038111) (lf 9529720846) (lf 14967038111) (lf 14967038111))) (node (node (lf 46731190542357) (lf 3195205) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412517) (lf 7895981169550786134046) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886822541) (lf 117660629778496) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927719) (lf 134152767569976) (lf 7449927719) (lf 7449927719))) (node (node (lf 48932092846103) (lf 3342709) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772813353) (lf 7084360464600666636328) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510330671253) (lf 16845488142) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438291503) (lf 972858889278324756) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29140078370853) (lf 98966247473176) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559197) (lf 116559775957036) (lf 12953559197) (lf 12953559197)) (node (lf 1008925627905638552) (lf 108859906113568) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2072827) (lf 9445777892120896274470) (lf 2072827) (lf 2072827)))) (node (node (node (lf 42334217805837) (lf 3227941) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 98966515908636) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933703852103) (lf 138550545711156) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709890961617) (lf 129752305074196) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 117110136316053) (lf 3408207) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447573) (lf 98966650126366) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322920488879407054918) (lf 117661166649416) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 57731139051561) (lf 134153707094086) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 972878684850667668) (lf 3383707) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703145) (lf 7896161319033439420456) (lf 106115288703145) (lf 106115288703145)) (node (lf 65426780905495) (lf 13288824902) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 9445831926520331796502) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026919682362613892) (lf 109961363914776) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8523341879) (lf 9297969756748374245422) (lf 8523341879) (lf 8523341879)) (node (lf 2056413) (lf 1130531060959739942) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 9445705851019532632132) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204359) (lf 70926889394241) (lf 9003074085033454960744) (lf 1204359)) (node (lf 1035927981128999046) (lf 7084261378811794538524) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 11806492703664705601568) (lf 112161863598126) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8389369933) (lf 1062968266563715099) (lf 8389369933) (lf 8389369933))) (node (node (lf 2080497675) (lf 3522863) (lf 2080497675) (lf 2080497675)) (node (lf 131403384971431) (lf 112160655638556) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874766045382) (lf 116560447045686) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1990891) (lf 15972810784) (lf 1990891) (lf 1990891))) (node (node (lf 87421443301523) (lf 3473755) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633258023) (lf 112160789856286) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916691) (lf 139651667968076) (lf 14295916691) (lf 14295916691)) (node (lf 16040943819) (lf 135255903092846) (lf 16040943819) (lf 16040943819))) (node (node (lf 990878240020267148) (lf 6420178589958019465240) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564861) (lf 7084360466799689891884) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571222) (lf 1130533258238197772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980628) (lf 972886377069330464) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 882795696851353733) (lf 3293443) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1400875) (lf 9371702679952213475356) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 139649654702126) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523620447) (lf 1153056753127964699) (lf 8523620447) (lf 8523620447))) (node (node (lf 1543675923) (lf 3440955) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 139648446742556) (lf 3691421747) (lf 3691421747)) (node (lf 100344237589254090412032012) (lf 9371846814931498893376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443613413) (lf 118758396592166) (lf 16443613413) (lf 16443613413))) (node (node (lf 6715326495144419672198) (lf 3211625) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418967) (lf 6420241649148895789096) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726246480931749908) (lf 9372081014206750490710) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104127590573) (lf 9445561705045130936332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8191210140077751713934) (lf 9371720692151699734552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 105564659515436) (lf 1548349) (lf 1548349)) (node (lf 123709622509781) (lf 1130537656821645332) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310323415) (lf 9445480653445977653284) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 9597722763) (lf 3440925) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 7527055294175667142684) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127008023060679) (lf 112162266251316) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332287299617) (lf 118756785979406) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 83418980840616371656237060) (lf 3162439) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987297813) (lf 9371720695450234617886) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 123158187999296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040927463) (lf 114362363281476) (lf 16040927463) (lf 16040927463))) (node (node (lf 48932092911641) (lf 3277175) (lf 48932092911641) (lf 48932092911641)) (node (lf 31339772715033) (lf 100066832859176) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406036) (lf 16845553686) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139654017663206) (lf 7674674278363839266836) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10773348923201055662084) (lf 100065759117336) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 16980091061) (lf 117659287601196) (lf 16980091061) (lf 16980091061)) (node (lf 761939) (lf 130852286480416) (lf 761939) (lf 761939)) (node (lf 2072701) (lf 7674728341350577111096) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13758472331) (lf 3162407) (lf 13758472331) (lf 13758472331)) (node (lf 25841409253391) (lf 7896026204447548293148) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874309) (lf 7527136373262611120182) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746397716005191888) (lf 91269531746326) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 117110136283269) (lf 3293523) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025301) (lf 100066161770526) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322920488879004368910) (lf 139651399532616) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 13282128667113555558440) (lf 129756331606096) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 237595) (lf 3506559) (lf 237595) (lf 237595)) (node (lf 7084382990303170461848) (lf 117659019165736) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 103367511432038939215052822) (lf 14496784472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 1044925280483049504) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30239724199943) (lf 9298077831044803428376) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575607) (lf 7896026214343152943150) (lf 12953575607) (lf 12953575607)) (node (lf 2056415) (lf 1130537659237564472) (lf 2056415) (lf 2056415)) (node (lf 70927023792239) (lf 9445831951809099235396) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1409392645) (lf 141304224555201) (lf 9076897093423981297774) (lf 1409392645)) (node (lf 57727112241189) (lf 86871887822876) (lf 57727112241189) (lf 57727112241189)) (node (lf 17248559293) (lf 116559910174766) (lf 17248559293) (lf 17248559293)) (node (lf 15101305037) (lf 1130538760896692312) (lf 15101305037) (lf 15101305037))) (node (node (lf 10671480971) (lf 3506485) (lf 10671480971) (lf 10671480971)) (node (lf 11745468585) (lf 116558702215196) (lf 11745468585) (lf 11745468585)) (node (lf 15772262603) (lf 117659958689846) (lf 15772262603) (lf 15772262603)) (node (lf 7852597349) (lf 101166076067876) (lf 7852597349) (lf 7852597349))) (node (node (lf 100615985504407) (lf 3375457) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 9298113863140357341214) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 9371909876321398472788) (lf 1744981) (lf 1744981)) (node (lf 1941613) (lf 6789068428839538032652) (lf 1941613) (lf 1941613))) (node (node (lf 1302559) (lf 86871619387416) (lf 1302559) (lf 1302559)) (node (lf 2056381) (lf 9297969755648862617644) (lf 2056381) (lf 2056381)) (node (lf 1777753) (lf 891797947900542990) (lf 1777753) (lf 1777753)) (node (lf 9298262528114529304756) (lf 1071971067906097184) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 7084324429206577840156) (lf 15772000427) (lf 15772000427)) (node (lf 125908377247941) (lf 100067638165556) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054815) (lf 82472767504396) (lf 6376054815) (lf 6376054815))) (node (node (lf 12013707411) (lf 3375425) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 7822176178857304195102) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114897932) (lf 112163071557696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443547813) (lf 134151559610406) (lf 16443547813) (lf 16443547813))) (node (node (lf 7896026205551489900678) (lf 3195245) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 94569274638376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319301) (lf 2064508) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135037413930598572) (lf 9076870017950147264524) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 35736342749209) (lf 7822203197156533583896) (lf 35736342749209) (lf 35736342749209)) (node (lf 8389140541) (lf 109962706092076) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509721) (lf 972862741730230294) (lf 123709622509721) (lf 123709622509721)) (node (lf 1144050111280365782) (lf 9076870031144286797860) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13624270987) (lf 3359007) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 95667980976156) (lf 130303739125925) (lf 130303739125925)) (node (lf 117661167575174) (lf 9298113875234985246772) (lf 117661167575174) (lf 117661167575174)) (node (lf 106389051217826615441096736) (lf 82473304375316) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 99516339626131) (lf 3293511) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 95668115193886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436432399) (lf 138551351017536) (lf 5436432399) (lf 5436432399)) (node (lf 16577847527) (lf 130855037943876) (lf 16577847527) (lf 16577847527))) (node (node (lf 10330573028833030774804) (lf 3375485) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 35737953443865) (lf 105564391079976) (lf 35737953443865) (lf 35737953443865)) (node (lf 1761367) (lf 16845668388) (lf 1761367) (lf 1761367)) (node (lf 1144045712696983726) (lf 9445705824631253565460) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99517145063557) (lf 7527136356769936703512) (lf 99517145063557) (lf 99517145063557)) (node (lf 9298023808193998979228) (lf 138550008840236) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 778315) (lf 1130537657895387172) (lf 778315) (lf 778315)) (node (lf 114852565098911132447113276) (lf 8707800052675719594040) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11610988677) (lf 3309863) (lf 11610988677) (lf 11610988677)) (node (lf 11142328850567594852390) (lf 7527136358968959959068) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119310502125765) (lf 105565330604086) (lf 119310502125765) (lf 119310502125765)) (node (lf 1153045214564909264) (lf 129752439291926) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7822230218758660702340) (lf 3490133) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 7822284265248361283614) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 116561923440716) (lf 6510223433) (lf 6510223433)) (node (lf 128108474212521) (lf 127557845188696) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1269907) (lf 6346382606463792283672) (lf 1269907) (lf 1269907)) (node (lf 864792845495894168) (lf 138549740404776) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 122610110881991) (lf 15838961772) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724936101522781798484) (lf 882806686598234144) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10847144912192706764806) (lf 117657945423896) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12819292335) (lf 9371765740242601426990) (lf 12819292335) (lf 12819292335)) (node (lf 1728667) (lf 1130522266879852612) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 9076870049835984470086) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 155655) (lf 9445881521099733975230) (lf 9445804936808404729936) (lf 155655)) (node (lf 100617059360903) (lf 1245208) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325151) (lf 105564793733166) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 1107993270875504708) (lf 6510321749) (lf 6510321749))) (node (node (lf 95118293049477) (lf 3506477) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 9298023790048298139676) (lf 16040452267) (lf 16040452267)) (node (lf 119311039013061) (lf 7822338321638029361206) (lf 119311039013061) (lf 119311039013061)) (node (lf 942187) (lf 12348489760) (lf 942187) (lf 942187))) (node (node (lf 17044108140551) (lf 3178841) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857884217955877012) (lf 9371810767442782191646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 117661435084876) (lf 15101206729) (lf 15101206729)) (node (lf 128108541313192) (lf 130857453863016) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 85837127537679366701088780) (lf 7822122132363240767512) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1007677) (lf 6715398563727063498796) (lf 1007677) (lf 1007677)) (node (lf 135804116164807) (lf 16846323828) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576213) (lf 1153022668266995744) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630814725) (lf 141304291655872) (lf 4630814725) (lf 4630814725)) (node (lf 15637749927) (lf 7084306414808068325404) (lf 15637749927) (lf 15637749927)) (node (lf 55531042086981) (lf 117659421818926) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832803997) (lf 1130538761970434152) (lf 14832803997) (lf 14832803997))) (node (node (lf 783713206178758790) (lf 3473719) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1581231) (lf 9298122869240100470812) (lf 1581231) (lf 1581231)) (node (lf 42336231399437) (lf 139650191573046) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852564549) (lf 129753378816036) (lf 7852564549) (lf 7852564549))) (node (node (lf 100615985488019) (lf 3539297) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 123155906297886) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972254741) (lf 139652204838996) (lf 48933972254741) (lf 48933972254741)) (node (lf 13429788191944845590604) (lf 1062926485121400844) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 86441664369572614550798350) (lf 6420241640352802766872) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1466539) (lf 100067101294636) (lf 1466539) (lf 1466539)) (node (lf 53332287348761) (lf 1130534357884059662) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798732086116386390070) (lf 1098997064119549984) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 11208351879) (lf 3195157) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 954875284611965060) (lf 105565196386356) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17114603743) (lf 127552744914956) (lf 17114603743) (lf 17114603743))) (node (node (lf 1220629) (lf 3522881) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 9371702681051725103134) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 9298113881832055013440) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047274567) (lf 127555697705016) (lf 7047274567) (lf 7047274567))) (node (node (lf 48929945346069) (lf 3178869) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 95668786282536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307415701) (lf 10403020812) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523735147) (lf 9445795893325266255886) (lf 8523735147) (lf 8523735147))) (node (node (lf 53330676293661) (lf 6715425574329711493144) (lf 53330676293661) (lf 53330676293661)) (node (lf 8389107757) (lf 9371864818334892130348) (lf 8389107757) (lf 8389107757)) (node (lf 123709622395033) (lf 1130538756467507222) (lf 123709622395033) (lf 123709622395033)) (node (lf 9372058511608756486326) (lf 8781587019075087368230) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 42333143932939) (lf 3522847) (lf 42333143932939) (lf 42333143932939)) (node (lf 12684992653) (lf 7527082315773431414812) (lf 12684992653) (lf 12684992653)) (node (lf 44535120453701) (lf 1474612) (lf 44535120453701) (lf 44535120453701)) (node (lf 123710025179345) (lf 114359142055956) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 117108525703317) (lf 3490125) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322573477) (lf 7084360459103108497438) (lf 134702322573477) (lf 134702322573477)) (node (lf 5033746447) (lf 116561655005256) (lf 5033746447) (lf 5033746447)) (node (lf 15503777959) (lf 127556637229126) (lf 15503777959) (lf 15503777959))) (node (node (lf 101165338640532) (lf 3506557) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107974297) (lf 109962437656616) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426781003847) (lf 16845832248) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896947) (lf 8781478923887937257494) (lf 7986896947) (lf 7986896947))) (node (node (lf 810742502202318980) (lf 105563317338136) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8523358271) (lf 6715425586424339398702) (lf 8523358271) (lf 8523358271)) (node (lf 1827037) (lf 1130517866820010022) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 9445795916415010439224) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1138821) (lf 70927023841377) (lf 9445804941206451241048) (lf 1138821)) (node (lf 819750800968704134) (lf 139648178307096) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11806208975238779568160) (lf 7896107279136445759534) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6241820749) (lf 1130531063778312272) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046286980775231620) (lf 3440943) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226767) (lf 7822338307344378200092) (lf 12819226767) (lf 12819226767)) (node (lf 972891882211819716) (lf 9298077847537477845046) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1990885) (lf 14496235552) (lf 1990885) (lf 1990885))) (node (node (lf 47832447049751) (lf 3359067) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 9298059819944828796958) (lf 31339772698647) (lf 31339772698647)) (node (lf 12470512451469814947858) (lf 138552156323916) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16040960235) (lf 134156257230956) (lf 16040960235) (lf 16040960235))) (node (node (lf 103914386137229) (lf 9297861658262689251352) (lf 103914386137229) (lf 103914386137229)) (node (lf 1007679) (lf 95669054717996) (lf 1007679) (lf 1007679)) (node (lf 135804116066455) (lf 17181139072) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 1044942872669356064) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074183301) (lf 3195139) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 92369446043676) (lf 128105521160357) (lf 128105521160357)) (node (lf 11953940565910847266820) (lf 138550143057966) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1826911) (lf 1108016358136594459) (lf 1826911) (lf 1826911))) (node (node (lf 1712269) (lf 3277113) (lf 1712269) (lf 1712269)) (node (lf 1581225) (lf 138548935098396) (lf 1581225) (lf 1581225)) (node (lf 59928820162573) (lf 7527172407557188288576) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443580645) (lf 101166210285606) (lf 16443580645) (lf 16443580645))) (node (node (lf 118208171532423) (lf 3309923) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669463) (lf 138549069316126) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762089264516544363790356) (lf 139652339056726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104127639725) (lf 8707691942095406694412) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 999886538786652302) (lf 94568200896536) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056363) (lf 7527136367765052981292) (lf 2056363) (lf 2056363)) (node (lf 53332287234073) (lf 1130531059751780372) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310421719) (lf 1153051255569743904) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13356032135) (lf 3424537) (lf 13356032135) (lf 13356032135)) (node (lf 11068316684945203691532) (lf 6715398554930970476572) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1630279) (lf 109963242962996) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 90169483231246) (lf 17114587295) (lf 17114587295))) (node (node (lf 46732801155093) (lf 3260741) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 94568603549726) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132676) (lf 117660629778496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986798663) (lf 135252279214136) (lf 7986798663) (lf 7986798663))) (node (node (lf 31338296188949) (lf 3162487) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339772813337) (lf 7822230227550390878248) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470204565) (lf 10403086356) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523735087) (lf 1098959680723746836) (lf 8523735087) (lf 8523735087))) (node (node (lf 29140078338053) (lf 9297969744653746339864) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980123837) (lf 9298113870836938735660) (lf 16980123837) (lf 16980123837)) (node (lf 977398781112287384) (lf 118753161642011) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2089211) (lf 9076870032243798425638) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9887797112474035109892) (lf 3260709) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 130303739076749) (lf 9371756723147742019612) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874311) (lf 139650057355316) (lf 57729796874311) (lf 57729796874311)) (node (lf 141302345474265) (lf 130851816718356) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 99516339626117) (lf 3457359) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859493557) (lf 9297969747952281223198) (lf 134702859493557) (lf 134702859493557)) (node (lf 12322848423588385046542) (lf 123158724870216) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1621353597059760200) (lf 140750776959046) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118759605084310) (lf 3408255) (lf 118759605084310) (lf 118759605084310)) (node (lf 106115288703129) (lf 116559507521576) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038939215151174) (lf 16845946950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880275) (lf 747687700647411744) (lf 16577880275) (lf 16577880275))) (node (node (lf 1026919682631049348) (lf 7822338305145354944536) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4228243487) (lf 9371756733043346669614) (lf 4228243487) (lf 4228243487)) (node (lf 1810587) (lf 1071947981182058534) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 8781713136357328388164) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204363) (lf 141304359002337) (lf 9445831971600308535400) (lf 1204363)) (node (lf 1035927981531652230) (lf 7822131141761518780444) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11806492703664705568800) (lf 9298077843139431333934) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6241755165) (lf 1130533263338471512) (lf 6241755165) (lf 6241755165))) (node (node (lf 25840603750407) (lf 3375413) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384971407) (lf 9298077833243826683932) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044953874766045380) (lf 116560447045686) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 133056612319460) (lf 16509747232) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 100615582834835) (lf 3490139) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633258007) (lf 7896161313535881281566) (lf 65424633258007) (lf 65424633258007)) (node (lf 16309215443) (lf 9372081008709192351820) (lf 16309215443) (lf 16309215443)) (node (lf 16040943787) (lf 140753461313646) (lf 16040943787) (lf 16040943787))) (node (node (lf 990895282651873428) (lf 6641539518842936737816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548467) (lf 7896017206044386557996) (lf 1548467) (lf 1548467)) (node (lf 9076770979996205891734) (lf 1071941932861472780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513980596) (lf 1044943972181000224) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1105927) (lf 3326211) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 6420241642551826022428) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 9372080992216517935150) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510338079) (lf 1153056754939986038) (lf 6510338079) (lf 6510338079))) (node (node (lf 3422724115) (lf 3506491) (lf 3422724115) (lf 3422724115)) (node (lf 7717953587) (lf 9372080982320913285148) (lf 7717953587) (lf 7717953587)) (node (lf 100344827885064449117683724) (lf 7822338327135587500096) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676933) (lf 127554489745446) (lf 15906676933) (lf 15906676933))) (node (node (lf 7895918115861830975622) (lf 3260777) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642742935) (lf 6641602578033813061672) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400518164) (lf 1835104) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 130307497500845) (lf 7674737324360576057356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 18144022470681) (lf 6641611576436974796824) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362575925) (lf 105564659515436) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764553) (lf 1130504671606538262) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310323383) (lf 9445561718239270469668) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11476770955) (lf 3473693) (lf 11476770955) (lf 11476770955)) (node (lf 11611234469) (lf 7822203199355556839452) (lf 11611234469) (lf 11611234469)) (node (lf 118210990497927) (lf 112162266251316) (lf 118210990497927) (lf 118210990497927)) (node (lf 70925010280481) (lf 127552879132686) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 86321931657363) (lf 3211591) (lf 86321931657363) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 6715398556030482104350) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854107422429315212) (lf 1572928) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577798375) (lf 118760409858116) (lf 16577798375) (lf 16577798375))) (node (node (lf 10330573015638421454868) (lf 3449251) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 35737953542185) (lf 9371765736944066543656) (lf 35737953542185) (lf 35737953542185)) (node (lf 9002984002601856041108) (lf 1269792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 131407344877742) (lf 8560117993903508357140) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10773348927599102173188) (lf 100065759117336) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12684992669) (lf 9298122878036193493036) (lf 12684992669) (lf 12684992669)) (node (lf 761931) (lf 140754333728800) (lf 761931) (lf 761931)) (node (lf 70926889558125) (lf 8707746009480191049784) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 95118293049483) (lf 3211559) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810447) (lf 100066027552796) (lf 61026049810447) (lf 61026049810447)) (node (lf 57730333745221) (lf 7822284278442500816950) (lf 57730333745221) (lf 57730333745221)) (node (lf 1013431976714764496) (lf 101165136543766) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 6641530511650192507012) (lf 3375445) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 100066161770526) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 138551887888456) (lf 1712209) (lf 1712209)) (node (lf 1621353597059530792) (lf 130855843250256) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 253979) (lf 3539327) (lf 253979) (lf 253979)) (node (lf 864792845495992488) (lf 9371909852132142661672) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441748167) (lf 16846094424) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 828753594659684384) (lf 2007157) (lf 2007157))) (node (node (lf 56628540203047) (lf 116558433779736) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575599) (lf 100067235512366) (lf 12953575599) (lf 12953575599)) (node (lf 1826971) (lf 1107986671322202139) (lf 1826971) (lf 1826971)) (node (lf 115457138711704186634747998) (lf 9445705852119044259910) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 2483134469) (lf 141304291885280) (lf 9445840982098098176110) (lf 2483134469)) (node (lf 57728185999399) (lf 9297870667660967264284) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559289) (lf 116559910174766) (lf 17248559289) (lf 17248559289)) (node (lf 16980386013) (lf 1153040260453302299) (lf 16980386013) (lf 16980386013))) (node (node (lf 11745222795) (lf 3522869) (lf 11745222795) (lf 11745222795)) (node (lf 12953444525) (lf 9298113862040845713436) (lf 12953444525) (lf 12953444525)) (node (lf 13758980235) (lf 9298122883533751631926) (lf 13758980235) (lf 13758980235)) (node (lf 7047258181) (lf 107763145932836) (lf 7047258181) (lf 7047258181))) (node (node (lf 118208171548823) (lf 3408225) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 117658348077086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369477) (lf 1736788) (lf 48933972369477) (lf 48933972369477)) (node (lf 68726792478797) (lf 882782497342226444) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 18144022421519) (lf 6346436649659320827928) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564851) (lf 9371756731943835041836) (lf 1564851) (lf 1564851)) (node (lf 53332287348821) (lf 936833944174329870) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041811574325428) (lf 1153035862406725664) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 7527046286976412385308) (lf 11745452171) (lf 11745452171)) (node (lf 117111747289221) (lf 9371765743541136310324) (lf 117111747289221) (lf 117111747289221)) (node (lf 1040479) (lf 9395503116) (lf 1040479) (lf 1040479))) (node (node (lf 14161191059) (lf 3408193) (lf 14161191059) (lf 14161191059)) (node (lf 16308936883) (lf 8264898036627138740254) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323595) (lf 7896161332227578953792) (lf 130306155323595) (lf 130306155323595)) (node (lf 15369543845) (lf 140748629475366) (lf 15369543845) (lf 15369543845))) (node (node (lf 7896026205551422750854) (lf 3244397) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 94569274638376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 2080894) (lf 117112149942421) (lf 117112149942421)) (node (lf 1067481769849749676) (lf 666610812324053006) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 53328528793625) (lf 95667712540696) (lf 53328528793625) (lf 53328528793625)) (node (lf 4094074925) (lf 109962706092076) (lf 4094074925) (lf 4094074925)) (node (lf 119311441666201) (lf 972859991139221526) (lf 119311441666201) (lf 119311441666201)) (node (lf 1144050111280365750) (lf 7231952430489609371686) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13624500363) (lf 3408159) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 9297942725255005323292) (lf 130303739125901) (lf 130303739125901)) (node (lf 126457260597382) (lf 9371900851529957670964) (lf 126457260597382) (lf 126457260597382)) (node (lf 106390194929471084095537184) (lf 9932374036) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 117108525670547) (lf 3375437) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 95668115193886) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449747527) (lf 139650862661696) (lf 7449747527) (lf 7449747527)) (node (lf 16040911047) (lf 134153572876356) (lf 16040911047) (lf 16040911047))) (node (node (lf 101715094462613) (lf 3391869) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511025036863824265240) (lf 105564391079976) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106587207) (lf 11141341222) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986913395) (lf 8781713109969049321492) (lf 7986913395) (lf 7986913395))) (node (node (lf 125906229469349) (lf 7822284261949826400280) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 139649520484396) (lf 1564735) (lf 1564735)) (node (lf 1007711) (lf 1130538757407031332) (lf 1007711) (lf 1007711)) (node (lf 141304224719085) (lf 9445669815625443835960) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13758472325) (lf 3326247) (lf 13758472325) (lf 13758472325)) (node (lf 11142328850567594852366) (lf 7822284264148849655836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595147973) (lf 9298023804341949300790) (lf 128106595147973) (lf 128106595147973)) (node (lf 1153045214430691536) (lf 130851950936086) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 7822230220957683957892) (lf 3539285) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 7896071241543333707806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395977) (lf 116561923440716) (lf 53331750395977) (lf 53331750395977)) (node (lf 128108541542600) (lf 129756868477016) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1269899) (lf 6420169582758764707864) (lf 1269899) (lf 1269899)) (node (lf 864792845361676440) (lf 139649252048936) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 122610110881943) (lf 16846258284) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724936101522781798452) (lf 891813885987192864) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10847144912193109417990) (lf 117657945423896) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12819292319) (lf 7527136368864564609070) (lf 12819292319) (lf 12819292319)) (node (lf 2056395) (lf 1130531062973005892) (lf 2056395) (lf 2056395)) (node (lf 141304358953199) (lf 8781623070961850581072) (lf 141304358953199) (lf 141304358953199)))))) (node (node (node (node (node (lf 155659) (lf 9445881521099197104318) (lf 9445831958406169002064) (lf 155659)) (node (lf 127005875364007) (lf 138548666662936) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371810785588483047582) (lf 9298023799943902789678) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510321741) (lf 1130538759554515012) (lf 6510321741) (lf 6510321741))) (node (node (lf 112710479093893) (lf 3522861) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 9371810766343270563868) (lf 12819226791) (lf 12819226791)) (node (lf 128107132035269) (lf 7896125297933001785398) (lf 128107132035269) (lf 128107132035269)) (node (lf 1594336947366314084) (lf 13153894432) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 30238650343447) (lf 3211609) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 7527172388865490616350) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 9298122895628379537484) (lf 123159329734856) (lf 123159329734856)) (node (lf 128108407095464) (lf 134155988795496) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 85837127663781805736280084) (lf 7895909108658213191704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516147) (lf 7084333445201925619756) (lf 516147) (lf 516147)) (node (lf 118211661586583) (lf 16509747227) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 891820483057057824) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000375941) (lf 141304157438144) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160359) (lf 7822176177757792567324) (lf 128105521160359) (lf 128105521160359)) (node (lf 46734412128261) (lf 9298122879135705120814) (lf 46734412128261) (lf 46734412128261)) (node (lf 16980353229) (lf 1153059508886437992) (lf 16980353229) (lf 16980353229))) (node (node (lf 1171597) (lf 3506487) (lf 1171597) (lf 1171597)) (node (lf 12953428137) (lf 9371909845535072895004) (lf 12953428137) (lf 12953428137)) (node (lf 59928551710733) (lf 138550679928886) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852564517) (lf 130852890460196) (lf 7852564517) (lf 7852564517))) (node (node (lf 118208171532435) (lf 3162467) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505339063) (lf 1294366) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327403610133) (lf 9372081013107238862932) (lf 64327403610133) (lf 64327403610133)) (node (lf 13429720636300764741676) (lf 7231952416195958210572) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 86441664369572064459407374) (lf 6641602569237720039448) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466523) (lf 100067101294636) (lf 1466523) (lf 1466523)) (node (lf 53332287332425) (lf 1130493676355878932) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086116386258998) (lf 1108004263508508704) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 13355835527) (lf 3277077) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 9297933718055750565916) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026932878649892996) (lf 9298023803242437673012) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101321375) (lf 129751768203276) (lf 15101321375) (lf 15101321375))) (node (node (lf 15944596496403) (lf 3547567) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638579221) (lf 6420241643651337650206) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306155323533) (lf 9371900858127027437632) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047274535) (lf 129754720993336) (lf 7047274535) (lf 7047274535))) (node (node (lf 31338296188951) (lf 3195253) (lf 31338296188951) (lf 31338296188951)) (node (lf 1515577) (lf 9371729708147047514152) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 16845471756) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826438324271) (lf 9076870019049658892302) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 53330676293657) (lf 7084360455804573614104) (lf 53330676293657) (lf 53330676293657)) (node (lf 8389107741) (lf 7896161321232462676012) (lf 8389107741) (lf 8389107741)) (node (lf 1008925627905638600) (lf 90168208162848) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1024123) (lf 9002983976757023670310) (lf 1024123) (lf 1024123)))) (node (node (node (lf 24740957888517) (lf 3178789) (lf 24740957888517) (lf 24740957888517)) (node (lf 15906349229) (lf 7896017197248293535772) (lf 15906349229) (lf 15906349229)) (node (lf 48933166964805) (lf 138550545711156) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345490649) (lf 118757188632596) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 99516071190661) (lf 3539277) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573461) (lf 7896017198347805163550) (lf 134702322573461) (lf 134702322573461)) (node (lf 7449698319) (lf 116561655005256) (lf 7449698319) (lf 7449698319)) (node (lf 9076870068535266164902) (lf 129755660517446) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118757524684948) (lf 3539325) (lf 118757524684948) (lf 118757524684948)) (node (lf 106115288719513) (lf 109962437656616) (lf 106115288719513) (lf 106115288719513)) (node (lf 47834326425623) (lf 13154607172) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896691) (lf 9076680872263355498518) (lf 16577896691) (lf 16577896691))) (node (node (lf 1026919682631073957) (lf 9298023787849274884120) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4228309039) (lf 98967723868206) (lf 4228309039) (lf 4228309039)) (node (lf 1810643) (lf 1130522264866586662) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 9445831945212029468728) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204357) (lf 70927023841345) (lf 9445831962804215513176) (lf 1204357)) (node (lf 1035927981531660455) (lf 9372080980121890029592) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 11806492703664705601592) (lf 109962840309806) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8389369941) (lf 1130538760359821392) (lf 8389369941) (lf 8389369941))) (node (node (lf 1171471) (lf 3457327) (lf 1171471) (lf 1171471)) (node (lf 16040583343) (lf 7896125283639350624284) (lf 16040583343) (lf 16040583343)) (node (lf 1044949476249747652) (lf 9371864823832450269238) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925351) (lf 15570108448) (lf 1925351) (lf 1925351))) (node (node (lf 84023517438318590189256710) (lf 3391835) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424767508519) (lf 7896125284738862252062) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 139651667968076) (lf 14430150867) (lf 14430150867)) (node (lf 15906726091) (lf 135255768875116) (lf 15906726091) (lf 15906726091))) (node (node (lf 121506572181645) (lf 9371648634557661675544) (lf 121506572181645) (lf 121506572181645)) (node (lf 417835) (lf 9297942734051098345516) (lf 417835) (lf 417835)) (node (lf 9076798002144061571270) (lf 17181925504) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664330421) (lf 1062957271447273504) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 15637881001) (lf 92369446043676) (lf 15637881001) (lf 15637881001)) (node (lf 11953940565911115702276) (lf 139649654702126) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6510338135) (lf 1108016360619688046) (lf 6510338135) (lf 6510338135))) (node (node (lf 13959807116) (lf 3359035) (lf 13959807116) (lf 13959807116)) (node (lf 105564794618024) (lf 139648446742556) (lf 105564794618024) (lf 105564794618024)) (node (lf 59928551661581) (lf 7896107289032050409536) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241477) (lf 107763280150566) (lf 15638241477) (lf 15638241477))) (node (node (lf 118209782210711) (lf 3342691) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617327796375) (lf 139648580960286) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 138552827412566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 130307900154029) (lf 8781478918390379118604) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 999903581552459926) (lf 94568200896536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056347) (lf 7822284272944942678060) (lf 2056347) (lf 2056347)) (node (lf 12691760790363645214744) (lf 1130533258775068692) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140204310421687) (lf 1153052355081388064) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 891803995751956615) (lf 3375389) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11068532865973856059428) (lf 7084333436405832597532) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5839069255) (lf 7822338320538517733428) (lf 5839069255) (lf 5839069255)) (node (lf 1843297) (lf 107761669537806) (lf 1843297) (lf 1843297))) (node (node (lf 46732801187861) (lf 3293509) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864357) (lf 94568603549726) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 9298122889031309770816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986798631) (lf 140749837434936) (lf 7986798631) (lf 7986798631))) (node (node (lf 48930482233365) (lf 3211639) (lf 48930482233365) (lf 48930482233365)) (node (lf 35737953558569) (lf 98967321215016) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406084) (lf 16845537300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773485231) (lf 7231952420594004721684) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 55528894341157) (lf 9371756720948718764056) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 9371900847131911159852) (lf 12685058221) (lf 12685058221)) (node (lf 1008925627905540248) (lf 118755510911008) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056435) (lf 9445804913718660546598) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10537246859) (lf 3309861) (lf 10537246859) (lf 10537246859)) (node (lf 8707709974640019669132) (lf 7084369465202851627036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745223) (lf 9372080995515052818484) (lf 57730333745223) (lf 57730333745223)) (node (lf 141302345474257) (lf 140747421515796) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 117108525670533) (lf 3539279) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973625493) (lf 7084369466302363254814) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407054862) (lf 1638472) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1621353597059760168) (lf 118761215164496) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 118759605084308) (lf 3441023) (lf 118759605084308) (lf 118759605084308)) (node (lf 101716973658265) (lf 116559507521576) (lf 101716973658265) (lf 101716973658265)) (node (lf 103366625961301253300994070) (lf 13959913552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 828752495148040224) (lf 16577880243) (lf 16577880243))) (node (node (lf 1368103) (lf 112160387203096) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 7084369475098456277038) (lf 8523341871) (lf 8523341871)) (node (lf 1827027) (lf 1130511270958104632) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 9003074065242245660740) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 80273610948740) (lf 141304359002305) (lf 9445804952201567518828) (lf 80273610948740)) (node (lf 1384489) (lf 7895918118056491204636) (lf 1384489) (lf 1384489)) (node (lf 11806492703664571351072) (lf 9371864819434403758126) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 8389369885) (lf 1130534362850115672) (lf 8389369885) (lf 8389369885))) (node (node (lf 3154370575) (lf 3391797) (lf 3154370575) (lf 3154370575)) (node (lf 131403384938639) (lf 7896161312436369653788) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 9371900852629469298742) (lf 1663051) (lf 1663051)) (node (lf 1876069) (lf 17180917792) (lf 1876069) (lf 1876069))) (node (node (lf 118207768879251) (lf 3539291) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 116558836432926) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 117661971955796) (lf 14430134419) (lf 14430134419)) (node (lf 15772246187) (lf 140753863966836) (lf 15772246187) (lf 15772246187))) (node (node (lf 990895282651873420) (lf 7084261376612771282968) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548459) (lf 98967589650476) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061472918) (lf 78067473276942) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513849524) (lf 1153030364848504864) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 6641602571436743295004) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 7084369478396991160372) (lf 117111478853765) (lf 117111478853765)) (node (lf 778327) (lf 78074720927756) (lf 778327) (lf 778327))) (node (node (lf 5570207763) (lf 3522875) (lf 5570207763) (lf 5570207763)) (node (lf 3691405331) (lf 6420223629252828135454) (lf 3691405331) (lf 3691405331)) (node (lf 100344827939109294114947084) (lf 7896125303430559924288) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676901) (lf 129753513033766) (lf 15906676901) (lf 15906676901))) (node (node (lf 7896026205551489900690) (lf 3309929) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802505322663) (lf 7527046293573482151976) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 138553498501216) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104127393965) (lf 9445705820233207054348) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 35736342749213) (lf 6715398552731947221016) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362575917) (lf 9298023798844391161900) (lf 4362575917) (lf 4362575917)) (node (lf 119311441764505) (lf 1130511268676403222) (lf 119311441764505) (lf 119311441764505)) (node (lf 140204310192311) (lf 9445777891021384646692) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13624254603) (lf 3490077) (lf 13624254603) (lf 13624254603)) (node (lf 11611234445) (lf 7895990175650529263644) (lf 11611234445) (lf 11611234445)) (node (lf 127008023044231) (lf 7896161325630509187124) (lf 127008023044231) (lf 127008023044231)) (node (lf 70925010214945) (lf 129751902421006) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 99516071190675) (lf 3227975) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 7527055295275178770462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898083468) (lf 138551351017536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638257863) (lf 127556503011396) (lf 15638257863) (lf 15638257863))) (node (node (lf 84628054252200188107210772) (lf 3187075) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737953542169) (lf 7822284270745919422504) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002017000365523092) (lf 2056224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139654017663150) (lf 8781478922788425629716) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10773348927599370608644) (lf 9297978751853001097240) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 16980091053) (lf 9371909854331165917228) (lf 16980091053) (lf 16980091053)) (node (lf 1007709) (lf 1130494776941264932) (lf 1007709) (lf 1007709)) (node (lf 114852675792889672658288700) (lf 9002893914660080746552) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 112710479093899) (lf 3227943) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026049777679) (lf 100066027552796) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333810761) (lf 7896071254737473241142) (lf 57730333810761) (lf 57730333810761)) (node (lf 1153045214564942040) (lf 108861718052886) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7822122132367603810436) (lf 3391829) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460773) (lf 9371765731446508404766) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436448841) (lf 139651399532616) (lf 5436448841) (lf 5436448841)) (node (lf 1621353596925313064) (lf 134154378182736) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1286299) (lf 5829873772398985314328) (lf 1286299) (lf 1286299)) (node (lf 864792845495992472) (lf 123156577386536) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415315) (lf 15570526312) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329415253) (lf 1044926379994693664) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10846928735012546469894) (lf 116558433779736) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12953575583) (lf 100067235512366) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 1107986673805738040) (lf 1728715) (lf 1728715)) (node (lf 115457138711704186634616894) (lf 8707908146763358076998) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 4630618117) (lf 141304291885248) (lf 9445840985396633059444) (lf 4630618117)) (node (lf 57728185999397) (lf 9371657643955939688476) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231151800) (lf 9298113871936450363438) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101304989) (lf 1153040260453589080) (lf 15101304989) (lf 15101304989))) (node (node (lf 10671480967) (lf 3359031) (lf 10671480967) (lf 10671480967)) (node (lf 1433773) (lf 9371900838335818137628) (lf 1433773) (lf 1433773)) (node (lf 15772246155) (lf 9371909859828724056118) (lf 15772246155) (lf 15772246155)) (node (lf 7047258149) (lf 114360215797796) (lf 7047258149) (lf 7047258149))) (node (node (lf 100615582834823) (lf 3440993) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957911) (lf 117658348077086) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734814781461) (lf 138552693194836) (lf 46734814781461) (lf 46734814781461)) (node (lf 68726792478765) (lf 936825693675978764) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86440483642843358226989070) (lf 6641584554839210524696) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564843) (lf 7084369473998944649260) (lf 1564843) (lf 1564843)) (node (lf 48934106603593) (lf 1130531059349127182) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 1044953867785797664) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (node (lf 15772016811) (lf 7822194192156302082076) (lf 15772016811) (lf 15772016811)) (node (lf 125907840311429) (lf 7822284277342989189172) (lf 125907840311429) (lf 125907840311429)) (node (lf 778271) (lf 90169349013516) (lf 778271) (lf 778271))) (node (node (lf 12013723795) (lf 3440961) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 92369580261406) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871749) (lf 8265096213702441074752) (lf 130305886871749) (lf 130305886871749)) (node (lf 1892455) (lf 107764488110136) (lf 1892455) (lf 1892455))) (node (node (lf 1253401) (lf 3260781) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 6715398561528040243240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319253) (lf 139654889193596) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135037413930401964) (lf 1044913185855111182) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 53330676293663) (lf 95667712540696) (lf 53330676293663) (lf 53330676293663)) (node (lf 4094074909) (lf 7822338316140471222316) (lf 4094074909) (lf 4094074909)) (node (lf 123709622493385) (lf 1130522263792844822) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050111280234678) (lf 7969822193439333613606) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 7453250302387237781643) (lf 3440927) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684992677) (lf 9371729701549977747484) (lf 12684992677) (lf 12684992677)) (node (lf 1035945575462789254) (lf 117659824472116) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 106390194929471084095471648) (lf 101165002326036) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 117110136283283) (lf 3391821) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 9297942726354516951070) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436399631) (lf 7822338331533634011208) (lf 5436399631) (lf 5436399631)) (node (lf 16040911015) (lf 140750642741316) (lf 16040911015) (lf 16040911015))) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (node (lf 11511056563710483300376) (lf 9371810772940340330536) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 65426915254343) (lf 11141079078) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679251) (lf 9076870022348193775636) (lf 7852679251) (lf 7852679251))) (node (node (lf 99517413499013) (lf 7896071238244798824472) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 138550008840236) (lf 4362592311) (lf 4362592311)) (node (lf 680011) (lf 1130504672680280102) (lf 680011) (lf 680011)) (node (lf 141304224719037) (lf 8781623057767711047736) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11611119757) (lf 3375405) (lf 11611119757) (lf 11611119757)) (node (lf 91277957943849737030778894) (lf 7896071240443822080028) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311039013063) (lf 9371810780636921724982) (lf 119311039013063) (lf 119311039013063)) (node (lf 843877) (lf 140747555733526) (lf 843877) (lf 843877))) (node (node (lf 7822230220957885309060) (lf 3359063) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 105563719991326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 9298113888429124780108) (lf 123709085556937) (lf 123709085556937)) (node (lf 128108541542568) (lf 130856380121176) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1286173) (lf 6715317487938654404632) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 138549740404776) (lf 516157) (lf 516157)) (node (lf 135804250415303) (lf 15973179502) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936101522781667380) (lf 936849882931986464) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 100617059377319) (lf 9371909843336049639448) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325175) (lf 7822284274044454305838) (lf 17114325175) (lf 17114325175)) (node (lf 1663131) (lf 1130533261996294212) (lf 1663131) (lf 1663131)) (node (lf 141304358953151) (lf 9003074071839315427408) (lf 141304358953151) (lf 141304358953151)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9408965512754617893054) (lf 9003074076237361938520) (lf 1161938600137375748)) (node (lf 127005338427527) (lf 139648178307096) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 9371810776238875213870) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 1153029267149291588) (lf 8389402717) (lf 8389402717))) (node (node (lf 112711552835717) (lf 3359023) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745419407) (lf 109961632350236) (lf 11745419407) (lf 11745419407)) (node (lf 128107668906181) (lf 112162400469046) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892581) (lf 13288128544) (lf 1892581) (lf 1892581))) (node (node (lf 47830836387863) (lf 3277145) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 109961766567966) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 9371909871923351961676) (lf 1728595) (lf 1728595)) (node (lf 1925227) (lf 140753058660456) (lf 1925227) (lf 1925227))) (node (node (lf 85837127663781805736280076) (lf 85772107743256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516139) (lf 7822203208151649861676) (lf 516139) (lf 516139)) (node (lf 135804116164759) (lf 16510050422) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706483601589) (lf 936856480001851424) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 11074117765) (lf 11074117765)) (node (lf 12416524453) (lf 7895963154052764991516) (lf 12416524453) (lf 12416524453)) (node (lf 11953940565911115726917) (lf 9371909855430677545006) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 14832738461) (lf 1071986461069115419) (lf 14832738461) (lf 14832738461))) (node (node (lf 14026924173) (lf 3178809) (lf 14026924173) (lf 14026924173)) (node (lf 1417385) (lf 123155772080156) (lf 1417385) (lf 1417385)) (node (lf 59928820162629) (lf 139650191573046) (lf 59928820162629) (lf 59928820162629)) (node (lf 6778560549) (lf 134151425392676) (lf 6778560549) (lf 6778560549))) (node (node (lf 118209782145171) (lf 3195235) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 138549069316126) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 1753174) (lf 64327135043605) (lf 64327135043605)) (node (lf 110016824868412175078228012) (lf 7674674273965792755724) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 105014031999119) (lf 6715389545532692463640) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056371) (lf 9297978762848117375020) (lf 2056371) (lf 2056371)) (node (lf 53332287332377) (lf 1130504671472320532) (lf 53332287332377) (lf 53332287332377)) (node (lf 13798700558169410289718) (lf 1153040260453302304) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11208417415) (lf 3277079) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 9371720694350722990108) (lf 59926403964941) (lf 59926403964941)) (node (lf 1026937276696404100) (lf 9371810779537410097204) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 17114587351) (lf 130851279847436) (lf 17114587351) (lf 17114587351))) (node (node (lf 29139004497941) (lf 3178821) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 6715389548831227346974) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306960629957) (lf 8265105220901695832128) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986864231) (lf 130854232637496) (lf 7986864231) (lf 7986864231))) (node (node (lf 48930482233367) (lf 3277173) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737953558581) (lf 6715425583125804515368) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007206597) (lf 10403037198) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523735143) (lf 828743699054985236) (lf 8523735143) (lf 8523735143))) (node (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 116559775957036) (lf 12953559221) (lf 12953559221)) (node (lf 8265118743802991411352) (lf 91269867290656) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1040507) (lf 9445705834526858215462) (lf 1040507) (lf 1040507)))) (node (node (node (lf 42334217674757) (lf 3195173) (lf 42334217674757) (lf 42334217674757)) (node (lf 15906218125) (lf 98966515908636) (lf 15906218125) (lf 15906218125)) (node (lf 57729259987013) (lf 139650057355316) (lf 57729259987013) (lf 57729259987013)) (node (lf 141302345490641) (lf 127553281785876) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 117108257235077) (lf 3359055) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447589) (lf 98966650126366) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449665551) (lf 117661166649416) (lf 7449665551) (lf 7449665551)) (node (lf 1908841) (lf 130855172161606) (lf 1908841) (lf 1908841))) (node (node (lf 972878684850667668) (lf 3359103) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107875993) (lf 112161460944936) (lf 101717107875993) (lf 101717107875993)) (node (lf 65426781003799) (lf 16845930564) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662547) (lf 8781623039076013375510) (lf 16443662547) (lf 16443662547))) (node (node (lf 1026915284316102788) (lf 109961363914776) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4228309023) (lf 98967723868206) (lf 4228309023) (lf 4228309023)) (node (lf 1810635) (lf 1044926381270302758) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 9076689904751377694788) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138823) (lf 70927023611969) (lf 9445840970003470270552) (lf 1138823)) (node (lf 1035923583082487942) (lf 6198817663272125448220) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 96718788228421268288241696) (lf 112161863598126) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6241820701) (lf 1130531064315183192) (lf 6241820701) (lf 6241820701))) (node (node (lf 25840603750411) (lf 3506479) (lf 25840603750411) (lf 25840603750411)) (node (lf 16040452239) (lf 112160655638556) (lf 16040452239) (lf 16040452239)) (node (lf 1044953874296258756) (lf 7896161326730020814902) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1990887) (lf 15838576672) (lf 1990887) (lf 1990887))) (node (node (lf 84023517546404981246148614) (lf 3440987) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 112160789856286) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309199059) (lf 138552156323916) (lf 16309199059) (lf 16309199059)) (node (lf 15906726059) (lf 140753327095916) (lf 15906726059) (lf 15906726059))) (node (node (lf 846763051944411276) (lf 6198817661073102192664) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 94905178124558540946620442) (lf 9371729710346070769708) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8191327264458147414166) (lf 1130522263121756172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134705544077493) (lf 936857579513495584) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221798021) (lf 3260675) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468516) (lf 9297915703657241051164) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 117111747322053) (lf 138550143057966) (lf 117111747322053) (lf 117111747322053)) (node (lf 794719) (lf 1130538762775740532) (lf 794719) (lf 794719))) (node (node (lf 1204243) (lf 3391803) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 138548935098396) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947140) (lf 109964048269376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241445) (lf 108862791794726) (lf 15638241445) (lf 15638241445))) (node (node (lf 118209782145159) (lf 3178857) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418983) (lf 9372080983420424912926) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974708232082422267924) (lf 139652339056726) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104127590605) (lf 9002839847275296391180) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 999903581552459918) (lf 9297933715856727310360) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9224227824150015983770) (lf 7896071249239915102252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12691792317210304249880) (lf 1071941933398343700) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 135805995245751) (lf 8781397866791225835556) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1006739467) (lf 3391773) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856059404) (lf 7379481341585722294300) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12027736550504451858438) (lf 7896125296833490157620) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 70925010280529) (lf 108861181181966) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 83418980840614172431630340) (lf 3342661) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 9297933719155262193694) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707800064226900869260) (lf 9371909865326282195008) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 6912794663) (lf 108864805060676) (lf 6912794663) (lf 6912794663))) (node (node (lf 48932092846101) (lf 3252619) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558553) (lf 100066832859176) (lf 35737953558553) (lf 35737953558553)) (node (lf 8117540287063797563540) (lf 10403102742) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203773452463) (lf 7305739396888977145876) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10773348927599370633253) (lf 7084369463003828371480) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 12685058205) (lf 117659287601196) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 127553751547936) (lf 778333) (lf 778333)) (node (lf 2056427) (lf 9445831935316424818726) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11610988683) (lf 3326245) (lf 11610988683) (lf 11610988683)) (node (lf 1433647) (lf 7822239228152575868956) (lf 1433647) (lf 1433647)) (node (lf 48933703852101) (lf 7379562420672666271798) (lf 48933703852101) (lf 48933703852101)) (node (lf 141302345441489) (lf 10066591766) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 117110136348821) (lf 3162451) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025317) (lf 7896026205547059920926) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879407022094) (lf 138551887888456) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 13282128667113555558440) (lf 127557308317776) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (node (lf 106115288604825) (lf 117659019165736) (lf 106115288604825) (lf 106115288604825)) (node (lf 103367511432038939215151126) (lf 16846028880) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 972867685371379744) (lf 16309182643) (lf 16309182643))) (node (node (lf 30239724216359) (lf 112160387203096) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341855) (lf 7822239238048180518958) (lf 8523341855) (lf 8523341855)) (node (lf 1827019) (lf 1130517868027969592) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 9076870048736472842308) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1089541) (lf 141304358772929) (lf 9445831973799331790956) (lf 1089541)) (node (lf 31338833174565) (lf 86871887822876) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953559225) (lf 7896161322331974303790) (lf 12953559225) (lf 12953559225)) (node (lf 15101305045) (lf 1130537661385048152) (lf 15101305045) (lf 15101305045))) (node (node (lf 9961448981879698046982) (lf 3424565) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8781505959233624260750) (lf 116558702215196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 630859) (lf 117659958689846) (lf 630859) (lf 630859)) (node (lf 7315726437) (lf 91270471270436) (lf 7315726437) (lf 7315726437))) (node (node (lf 87421443301511) (lf 3318163) (lf 87421443301511) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 116558836432926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1089988771796639890) (lf 117661971955796) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9224444023324234301610) (lf 8707502790911056789516) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 8117414155484147122316) (lf 86871619387416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548443) (lf 98967589650476) (lf 1548443) (lf 1548443)) (node (lf 9076798001593970114710) (lf 85221680873486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 1062963868517138464) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 6715389547731715719196) (lf 11611234443) (lf 11611234443)) (node (lf 125907571875973) (lf 7822239241346715402292) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523604055) (lf 81373255860236) (lf 8523604055) (lf 8523604055))) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 7084306415907579953182) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939107644646129676) (lf 112163071557696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443547845) (lf 130853024677926) (lf 16443547845) (lf 16443547845))) (node (node (lf 7896026202252887867526) (lf 3342697) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 7822194198753371848744) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771155) (lf 139653010145376) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135037413930598604) (lf 8781713105571002810380) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 53328528793629) (lf 7527055291976643887128) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362575901) (lf 9371810775139363586092) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509769) (lf 1130517865746268182) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805189939383) (lf 9003074047650059616292) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11476787339) (lf 3522845) (lf 11476787339) (lf 11476787339)) (node (lf 15906218155) (lf 95667980976156) (lf 15906218155) (lf 15906218155)) (node (lf 126458200129735) (lf 116560312827956) (lf 126458200129735) (lf 126458200129735)) (node (lf 106390194929471084095537232) (lf 130851414065166) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 117108257235091) (lf 3260743) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 7895990176750040891422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436432455) (lf 139650862661696) (lf 5436432455) (lf 5436432455)) (node (lf 15638257831) (lf 129755526299716) (lf 15638257831) (lf 15638257831))) (node (node (lf 10330573028833030774806) (lf 3219847) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 31339638497305) (lf 8265006128515753967656) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002018649834291348) (lf 11007123492) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139654017630382) (lf 9076626827968315326484) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 99517413531813) (lf 9371765728147973521432) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091037) (lf 1409068) (lf 16980091037) (lf 16980091037)) (node (lf 778323) (lf 1130504672546062372) (lf 778323) (lf 778323)) (node (lf 114852675792889672121417788) (lf 9002902921859335503928) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10537246853) (lf 3260711) (lf 10537246853) (lf 10537246853)) (node (lf 11142112669538808283150) (lf 9371765730346996776988) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614661) (lf 105565330604086) (lf 114912455614661) (lf 114912455614661)) (node (lf 1153045214564942032) (lf 118757322850326) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7822230220957885309074) (lf 3424597) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 7527136360068471586846) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223437) (lf 7896161338824648720460) (lf 6510223437) (lf 6510223437)) (node (lf 128108608430249) (lf 140751448047696) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1302683) (lf 6198808653873847435288) (lf 1302683) (lf 1302683)) (node (lf 833265998702641304) (lf 1376296) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441748119) (lf 16846225512) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 1153012772662198304) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10847144907794660253702) (lf 9371900836136794882072) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 17114341567) (lf 9297978763947629002798) (lf 17114341567) (lf 17114341567)) (node (lf 2056403) (lf 1130538758749208632) (lf 2056403) (lf 2056403)) (node (lf 115457138711704186097745982) (lf 9445795924111591833670) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 2483200005) (lf 1157564759124213952) (lf 2483200005) (lf 2483200005)) (node (lf 11342766245) (lf 6346436651858344083484) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 9371900848231422787630) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 1130533264412213352) (lf 14832804045) (lf 14832804045))) (node (node (lf 11745222791) (lf 3408183) (lf 11745222791) (lf 11745222791)) (node (lf 12953444521) (lf 117658213859356) (lf 12953444521) (lf 12953444521)) (node (lf 128656552321162) (lf 1490998) (lf 128656552321162) (lf 128656552321162)) (node (lf 7852630117) (lf 118758262374436) (lf 7852630117) (lf 7852630117))) (node (node (lf 118207768879239) (lf 3490145) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669491) (lf 9298122870339612098590) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135158293) (lf 139652204838996) (lf 64327135158293) (lf 64327135158293)) (node (lf 68726792429645) (lf 972854491231813644) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 86441664234464075638292494) (lf 7084306412609045069848) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564827) (lf 7822239236948668891180) (lf 1564827) (lf 1564827)) (node (lf 48934106603545) (lf 1130533258372415502) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975260759) (lf 1062968266563715104) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4765048839) (lf 3244301) (lf 4765048839) (lf 4765048839)) (node (lf 15771984011) (lf 7895981168451274506268) (lf 15771984011) (lf 15771984011)) (node (lf 125908377182341) (lf 7896071253637961613364) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523603999) (lf 108861046964236) (lf 8523603999) (lf 8523603999))) (node (node (lf 14161207443) (lf 3473729) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 92369580261406) (lf 16308953267) (lf 16308953267)) (node (lf 130305886871693) (lf 116561118134336) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449944167) (lf 114361557975096) (lf 7449944167) (lf 7449944167))) (node (node (lf 18143619768341) (lf 3285391) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 7084333443002902364200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007239381) (lf 139654889193596) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135037413527748780) (lf 9445705821332718682126) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 35736342732825) (lf 9297942723055982067736) (lf 35736342732825) (lf 35736342732825)) (node (lf 8389107765) (lf 112161729380396) (lf 8389107765) (lf 8389107765)) (node (lf 123709622493337) (lf 1130533258909286422) (lf 123709622493337) (lf 123709622493337)) (node (lf 1112522164304265398) (lf 9002839861568947552294) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1155085) (lf 3473695) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 6715425576528734748700) (lf 11611185293) (lf 11611185293)) (node (lf 126458200121478) (lf 117659824472116) (lf 126458200121478) (lf 126458200121478)) (node (lf 106390194929471083827036192) (lf 107762072190996) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 86321931657349) (lf 3440973) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025331) (lf 9371729702649489375262) (lf 134702591025331) (lf 134702591025331)) (node (lf 7449747471) (lf 112163608428616) (lf 7449747471) (lf 7449747471)) (node (lf 16577781959) (lf 114362497499206) (lf 16577781959) (lf 16577781959))) (node (node (lf 119309428007063) (lf 3441021) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719541) (lf 7822320299542938452008) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106488855) (lf 16845684774) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852679219) (lf 828744798566613014) (lf 7852679219) (lf 7852679219))) (node (node (lf 125906229502117) (lf 8265006119719660945432) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 139649520484396) (lf 4362592303) (lf 4362592303)) (node (lf 679963) (lf 882796796832153638) (lf 679963) (lf 679963)) (node (lf 141304224653533) (lf 9002983986652628320312) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13758603405) (lf 3391789) (lf 13758603405) (lf 13758603405)) (node (lf 11745452199) (lf 105563585773596) (lf 11745452199) (lf 11745452199)) (node (lf 128107132035271) (lf 109963377180726) (lf 128107132035271) (lf 128107132035271)) (node (lf 942181) (lf 11006148640) (lf 942181) (lf 942181))) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 105563719991326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432137) (lf 9371900864724097204300) (lf 14027432137) (lf 14027432137)) (node (lf 1049465172316979368) (lf 140751984918616) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 18143888187405) (lf 7084252369413516525592) (lf 18143888187405) (lf 18143888187405)) (node (lf 499763) (lf 139649252048936) (lf 499763) (lf 499763)) (node (lf 119311441649815) (lf 16846274670) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724904574675183108148) (lf 1044936275599491104) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100616656707719) (lf 123155503644696) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 7896071250339426730030) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956932425629850) (lf 1071964473856475204) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106334) (lf 9445795929609149972560) (lf 9445881521099734106334) (lf 9445881521099734106334)))))))
set_option maxRecDepth 524288 in
private def p38929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200a09ac139002204d28cace8d1d06087473f47a392aa252c3d15193804e078a8c8c3e10c66441a8c7c9c906b2310a8c6c0b701e5414e3bb8a988f37185c2de86728f2b1e6c34587948e7f004c03a90528e7b1cfc344873ca3170e641c88813100946264b08881928222028c3c6730c86207433c4885918a22128c2c6c30de1460e119827aa3031aec0f5517f8a7617fa0d7c397072219140d7517d864a0c7c1d7517b82fe2aa28bcc3fb07fe084a8bbc3f9067145d605b8132a07b09ec3e3903ca2e702dc07c517181de0bfa8b7c7cb0f92207a8b3c3af0f831db416047bd8f7a1a3c3e0513b85620e3c89d8958a0d305dc83485fe81b7036c8b3516d8dc2084a33dc6170c32112233cc67b0bc619e28b5c973116b0e3c46288b4a2d30c6c4b688a192a622828b3c6230829459624f85fea2c71eec3dc83370b1d4586195858e832b05d40ca515f8c8a19ca8aec50f0ee125164ab8944a2b70b7407951598ff61d428abc2370029455602a849ea2a70c340fc515184de1d4a8a7c03f089d251e49f8946a29b0adc1d7514b805a03d28a4c6dd0d25451e05f85770a2d45163ab892e9be311ac6b54db19be20b2c6d85143846a1d4a8a0c95f11ef254c47b513f8d261f343b585fea27b1b4437e513b92d222b289cc3df081944de48d865aa26b255446851338bd617f426651319a9e04fc6a5512f8da21bea893c7cd224d44b616f83aea2571a6c2388428a2531d4c11a83aea24f1d9c2ff51258d3611cc378512380760c2c0fb912186b621c44aa88a6a23f1e343f4511d816e03d288dc1ad08060ffc3aa5119892e181425851178c96100c402504987f64122883d1070cb5445630f842f0999444e3e586470f6a200a888c17307ce04140d0510f82e60fac04a81a2a1b70f7c86d510d8f121e0c349510b87861c843eb51098cba441e2089103923e248446041ad82ee06b23f5c7cb07ee190c40b88030db20f2c30d87eb0ba71c2c07e44b98c86440a259c4b30ba612e2882c6030b4a195a881c7cb102e44061fb88049a6f15bc41b885c9a6b17ac2f181ae99a3334469b880d1a6943fe0b8865b0a4a061287ec6250fd503f63e487e90fd61d94358869281ef03dc00680fc905b00b4221482b800e20b441550fb8e22127a87ac04921e943e632e87f721ef259c48c484b92a6212a87ac58b0dbe117a879c401100d43c63568440a1df1a740e850ed87fa2002875c5450b9143a629c85470bfd439e36b8223041d439635f86f2a1c70afc1d750e18c3e134286fc2b70675437601680f8a1b70ee420848a990ce22a286cc0130265435e3f88d3aa1ab255449750d3816e04da403c7cb100d22ae49f88aaa1a300bc00a4da38a1a17fa421c6b3098e1122001d0d10de100060018001108536866d18da10bfd43464338930a19f1aec01784449087033c42185ac90cf255c43350cd8ab216b2865c7650f7d43262bf847d08b1431e36a845aa18b15fc23e845c90df02e41d74835906a21ba02ec17b00b9425e846842a920f24fc4834859a12e2162861c013027542be8578858a18313ac85fc83910bd410e35a873a91d7410c47550bd8e161d4285dc7cb04261b743708806a1731b8c22d50b78dc2084285ac0b7026142ce27e8672a1630f4c0c950af92d22462856c0ed01b60052855c0d701ce00520c9c623032542a630f854ea14f1b8c22f509582ea4252852c6e30425428e2868554907f253c41f509382ea424a473c96911cd211649f88449277253c49d49058eca1e4244dc6190999210e4828842907b20f444d50a18c360f4484fc7c90fd523264ab88c8a13b1b8c10848fd92d223f284dc84f123520e641c88ea90ff257443f509992b6246a84bc96912b12406490890091ff205469c4837906e23fa845c17521154256313909387920652466c8cd122e21b2482c957120921563138854a123225c4a98850a11718a484548018f962002847c6f1211b23244ab8930a1170f5c0ca50898e161ce2843c89712a6257a842c6d30df5420e35587930d1e1bea382c6870f751c0e38186870e09420634786910ea141fe34386890ea141f641d8962a0f703c421d8556a0f3259c4ac5077868641d61d18296a0e7023414b50718f920f5439a87eca09b1f14826505187ba4142837d057081d41b645d884f92ba213a835d057081941a605f81aca0cf22ec44ac95d11294196284856ea0c7021c0ee826ca0c3030c82fc7730aa1417615b905b846a0f341d7505982e218540c2505792b622ea82ac3cf01c21052829c19503220f3c07c505185620c6a827c36702d5413630a87d4a09703a40b6504982ee04640d650478d561bea822c6b7088d1d5e4aa88708eab1d543468756924b25cc20688c3907a230a448c83d112120a641489250d0940f681e87f6a08725044b7504186ce04740b5503f84f640f64b7888d9282223281dc40107e62072443c969110d40e605b8014a06f05dc0d750358a1a15424adc95d12b540ce0b983e10822068c818c8b9205f25a442c502d92e22186490886092cf25a44b3502b882240a64b38969117121560ba808907a6065241dc83b10a9064e0ba80e30325409e348868d02ee06b408d81190f7d10560ba8192882710541be8412a04b05c430483b703860612811c1730c660f840d050218932132a330c4f71a11197e33085cf0cbd407e1a783dd0825) (ReplayFast.packedGroup 6 0x1a83bc3f920ed49862548428a11b42349215097a4861a6c0109096a4871a6c377523b8db61172917c4a9225546d63598444a3230e4419d516380da0052840d0810f71456e83f912ea23f420491751198c8a40da885c61d079e065287fc61d032141ee14490518dba083a4b4c845000d25764c381c313c1255636a845c92a7182487f49518dc2458a4a0c6c5236924fe0de9190925b1b14921492b8172456a494c7c5221524863e4911e8fd71fac25c491f89ee446248bc61f20f506160b88184833b05cc0ce41a382e6068a3ecc7c50fb1061e0b88186831305c40c4418182e206020c1c171030524561a39050834b05cc0d241a182e606820cfc173033d1fe63e387f88feb1f1c3fa47f38f8e1fca3eac7c50fa91f5e3e287d68fef1f1c3fb48c588e648ea431c8c510c5215e462885691f3248448f48e3924223e245bc92111c520ce45b88329163245c4584831922e20c2484c9171211236648b88d891c32504470489792a6225a459c95d116520be4ae882e91bb257446e48ef92d223ba44ec9691139244649f89508a172554285482792aa209a342c92d0d09243e4958684921b24a434245e1922a1782485c90f0bc123c648885e091df242c2f048b3921a1782285c8ef0a1522c6478850a871f22cc1c748af91620e3a417c8af071d001e4178006904f209c00348319062001a419c833000d47163ed86b12389497e3488738a41b05d4906525d8db6115a8e6c1612399496e30e915ea34716c48d151dd807e47728aec7cd22b9462e321918aa1fb1f2487e510f8c7a443a69ac3f51a6944063e59100a193012486450c580924312060c17901811dc63e687708fff1f2c3ff48038f96200a402c7cb1009408e0de9022831f05d40c7419182ea06420cbc175032d1c5e3e787168fd31f243f447e78f921f9a3f2c7c90fc906ae0bb81aa836305dc0d841a982ee06a23f6c7c90fd941361e2904ca16f011c85b521b8dbe486a889c3fd2225445e3e59116a14b012c85250718c4a41c292cc4c30889495e1d1839d06754956286858ca4a7044400a524588e64912928d175249f026400a523585ca0eba489c5e1071e48d4489524d8dbe116a91dc0212475492e36d845aa48f1c2c39b50d5889e491c46c48718d8621c486a9184a3ff1acc8ff505d87f2417291ac921116521ee45b887a91a3086c91a487190e223440fc844f060e156409b524989361342917c6d9245d491e48b89350dd549160109125211a48ea87cc63121f1106620c83aea487086c8a99145a28a1bc285bc337216d4906194923f8dc2083239fc6270e7d466e36f919aa47b15fc91348f592ba23d291dc69b235145fe836840aa24f449c2ff80bf0a2d429e02590a68a9315248bf523984ea07da91bc6e308b948d63629204a3f71c3c8fd523384420c9c1bc5151a2a207da918c6d923c948be3fd87b8a45b011c19b916ca457157c227522980921172913c04908b14896193909ca44701542ff5221808a117a8f3c6e123cd45663859158a43f1c342ff51fd8fa634e22c4c58923f9487643d8685116e24b28d9c0492365486e024858b08b9469e01d91a6a433187c2a849578d8e1c243d38927129924e64ab8938a42f1a8c293877ea2430c348909152a42b004c05152138a82172a908c4610df525268a9875b10f61dfc45b8948a41f190c33b48ad92d222b41c751e98daa47a2002c147000947b605881430a46008406751c98d1a1bf24a7d1cf0159240e3b287b891ab47b43df48418d221d4a2d6c6a30a4e10aa2abc0951649154e4688955120616b2086c19b1639025e2a985e50aad00e601f91c8800b00e42af819b089e043446a8005129e210404b520d8c460642905c6fd24131a243a95207861e1e9a902c30b03f147fe01491fe85d30cac1bc42dd85d20b741d751c9a3b247248a947258e121c92901c76d075d48062ac87bca3671b5424091b2a393472446c51ff899211128f4c6ad23d147f62c185fea3f70a0412b91f980ae09028fbc15b06ed0cd61978335075d47d636a86fca3e70a8c618492792ae249c342494b92aa252a8f8c6d508f61ab438051ef890e1c0a8f6c68b0df9454e3669152a3d71c2c39d51e988f61bea8f3c329042147963858752a1a7056c86951e38dae477e35491dea387470c39b47a9909e216a3d2c23d075d1a063d486810f49478636b91df84461bf28eec6cf03f1476e36986fca3b31b2c2ae844ea3af100c8eac64b0359474e00486b70a82111a8e8c54301e9473e1318255075d473600480110a8a0bc407c51cb8f7a1efc36c84b8a393245c43c51c78d2e1bc23acc6d90f861a443ac457b8af615de2bb85fea38b1ce48e1c6910f21470635185210855165616187968b27164c2f68594a37f012c85c51bd8b6a46ee2868590a353148c21548d7862a46a2086c44f021a211c46b43418d9615a4227433f867e0e6c1a051b98d561c028dbc79105761e528dac30d043607e48a286f2a36715fc22e51b1801a002409851af801204ca8d6c68f050e46ae021820ea3531b1401d81f8a34f02c40a0830b03f2043c43b8847927e211a8d2c04508b50c160ec80f106030c141c98300a347185c8d0c6410ce54276025909ca33f046c3248590a33b038c3118550a33715f422b5199890a1ab437d4c45a32e31141e18b90a32f0ee41d983b5173104e62f485e307fa)) (q (ReplayFast.packedGroup 6 0x140c28084b305460da4334861d0c364c545dc80a901561cf41e38d35083a0fdc7018dde91cb381c4728c289bbf236c69e4d3586d634d45018ced0b52346a69ac73d1c0e2c949808f9e977302a469a48858e422aaa1b4c5011a1213cc2818501261a12cc1518bb91a720da428084f30a064c3425982a317721cf444248e58e963d0479b80952621236e5948bdb185a2ab404a8f16910b18443e284f319da327c68d8d271c0e125c210859d0a1218d422684af11b6239c47e88ef09d24d0470887411a76198c880436989e6140c280930d09660a8c5dc8e03262a0da43088bd719da30a468d8e0704660f0c24b8421266212bc55488e500d2221412743698c8219d41e38cef194230ac68e8d3d08421f2c25c83f710061ec420e85750ea60da4344871116f2083422085ff03de377a701cd091c06381e98c8bd69c0733b43f787550f8e1cf45eb8d391852346c1e186110c76125c3a58421095e389c7f588db11c220b447789611eb6147c3ec4dff8e9630aa5dcc3c70f921fa484f87850f161dcc38c873b08821a34386870b0fd61eec5dc86410cea16642dc8e2b19da346c68484970c16108425788df11ee14a428385ff1c0637fc3f88e069c5733c46868d1f140e125c3058421095e237c47b85330186032420a8aac9773115c69d8c9f19da349c3d0844d268a3f9c6078421183112ce9868c9f09661fac69d84b310320f2c280861b0fd2427c358873b0d221e5c25988190c364cb425983cb1032186c3f4909f0d62140439d868d0a06115c693930d09660f2c40c861b0fd2427c35885010e761a3434887eb0f760fa43e382a30e16140c31b87a1268e31245dc8c0d26860eec15882331c5645ae8b587f8a68f30a49a2c74b089a3fe29a1c74b181914de29b85fe896714042598d08a68318ec22687a10b3a14242b5533f8c3a49ca259c4b31a714cee3d087f489672f5c63183c30e42184424b850309e64cc499d84b30fb22584470933d896a01a455444b3892e1dcc55483c30e42184403484b511ca238442b8961031224a406388091a36280c30b85bf0cea17b4259532f856222b2996c641265912ce2a68551083e030c99784b2a677182c1dd933b0e421ddc3ec896112c6238441d84af26721084543533b8c1633bc555842100d24ce499584b0a6730eec3058069266f03340c4533581424462999c5bf0c2e19d2998c61d079202ac0ca532fa6560622996c5b10ce91bfe36886fe91232244476532b91c2214a994c90112e14c9e45b8962a64b1ae40f2532392c2238425a532180fa0652424c84f10914c7e2a8854d263b00b48da531ba1220b6298cc7211a714c5e01581e2a62b1404684531381fe1e7419e5311959601a450b530f8e421844494896111c212d4257806908422a5a986c3f10152446459280ab21260a8c15480a90a024c0c5eb8d09155201a471a530b8a061c0a984c09518554c1e35781e4a12718748494f1780d21c8478b530583ca078c3438009041d4c0e04a8c28a603280c0d98aa89d5f18740ca4e7587e20d9420e4e719cea00fc01e8e709ceb3abc01d8e7491534b5416688a88a7b179429e9126831b009407d8175031a17fa81cc04120714bfe36781f6a5fb02e416052158082485409d4889905e222413d52fb8c86200a97cc04524950a560218294a5ef00948b180faa5eb1a443cb52f38586058407b52f18d1e2102977c02703cd4bb645c84108af31aec2bc422b805608aa975c649206d1da63b482c083d300ac35c82f903d127fe27b89fea5d300a4221527988f249e2973c6bb005e112202ac05521f54b963898240a5c71a443448796a5c31a7435f86f0a5bf089c17781e88af300bc22345738af215cc2ff52afa55e074a96ec543105949960169264a4b300a492c48f1896a2384478422b84561abc96dc2ed03d14b5616692d4a5b3012486352d78d4e10a296ac6a503a549863539260a5a7121437f52d189321c5a967c6d50dfd4b3615b833c915322a41ad52afa55e033a8dcc6d508f646e2965c4890e051c0636a84810e014b26371820ea58f094c1d7508fa11e10a2902c03b2409242e47b890aa58b1ae40f452c3856e0fe419e52c18bc6164295fc68708b54af604084cea57703a481a52b9822a030295bc6af03cd233e2f68672906b233c41a81d286bb22ac1ae5079a0f21fda95ac6bb03d14ace35d81e6a563097c0f3455fa456157c2a940038d3a000a957c84510d54ab649886f0a4a303841e7889f8c4e105226ac89f0635133e26785e709a9447e3fd911ea0a302dc9284295852a4142846d08d245d48ae01e922aa5570ebc12dc25b0e1e4a72954c65b1166246a86ec0b721b94a9e15b82faa54b1b8410752a3857e4572950c23d0d254a7e2a58448a53b014c12050818db2420294dca032533168c6935297a0fe44f294ac6d10d521bf2949c3fd075d4a4630d87e4a51f213c812528d872a0652945c6970dd54a2618e8136a50f0bc42a6528592621baa941c6db08bd4a06201927f8c9640da93ec619099549ee06e80c0a45f007491752798a86111a93bc391068549d62f78676a4e70f2420a527187ea06a2937c2b90181240e3698902a4db187c935c54f126f17d426648338c32133437ac5ef0ce51bce41989368cfb1bd433e86f2a4d319140d55267925e1baa932c54b2089498e32581b0908f126c02e4007908e) (q (ReplayFast.packedGroup 6 0x115aa3ec63f034550be022942ea8f7002405154799aea51dea2c8cec96af05ec0bb8abb8086028a514c17502ee2d5c51481b5157551d630a83c50fad51ce88792c9a062103a6cccd9909be13747044da180964b226cdc8bb081522fe44088be9b3317f42f985eb0bf2366c6d084db1b3151c61a18378a3a305e40ba91d096cf2cec0348b66a8df35a4235846d28b635b4a228d70967b0c2c59e546d92d2033aa35c6db23c951a625188eea8cf516c6ba54658336354aa31c6d70df951860bc817500560bb40b080f2a8ab120ca2a545f8daa1bea46dc6a911b61cea8ccc6a909821cec3469198a7e300ac9f8545d8da21d42a2dcd6908ce3592a2ccd6d08e23592a26c6b32899515e24184c128ab150422054538b6a1172a28c6d922b1513e4018750a89b13048f5544b82f205d401580f4a8931c2c8a4528782f205d42f585f901ea4a1c07954438d66510aa23c17902ee15fc09954458d66120ca21c4c1088951060bc943f82f6005297ac4a10a320b0c97a543d98d22034635543b861a2d1aa1cc179073e0e940bb81330276057c19d543786da0beaa1acd65005e355aa19c633280150c636b820ea85f05ec0bb80a2a85b0f84207419f820e067a8ecc7f9062209e2490c62107a224822a9c55d0aa647621b8c0ef01c60dc2a15c2ef03c950a60348186a65713dc3028069030e4cac42054278d661ac42a654259022181c83787d6a847228445e54218f9e1c442ff541f8c46016402885ff07320652a0ec60911c9506e845802527ad5066092812b0029505e31887c702e2182445953f185f24fc2420c605108150563c2878b0d25504e1fd8649025a06b2a08c68f0d0e1e5aa07c49309161b5422f540d87f604640d4540b8c92046c0d554098c92046c0d6540787da1d2c81e540587f604a40d45403a136196aa00c1a327ff42bc32d53fd87ea100c41153fb88e23c1a9fcc3d70fd14fde284859f0a594c8e308932327054e063149380a7af18a49eb53f5a36e0bea9f9c0e106014e161da9384a7e31ae40f553dd8c524f729f7c64710054fb6071920ca7530f3c9d449298c0a3d04494451d82e618f424b88ef0a3a12da9f5c18900be02b29f4c50911dd4ed63da93b4a7cf148467253e5892e23ba9f1c11f02d54f862008804a7bf187482a53dd81c24f5a9edc07f21154f6630d8643102619da9ebc3d708294f561eb908b098a43f29e9c0950e9609ea9e8d0290fe94f3e2809186a79b01fc0c853cb8c8216e433953c987ee205c9df539f8c364e7a9e3c74b207e1fe29e2c77705ad4f0e1e588191ce94f061e5909ea73318fc1f787a127314efe1e3836b08394ef6021820aa77701a412753b9846607bc13c53b7a43648dc19d5373a6e6257a9dac12106794ece1f7863f0fed4ec63218674a75f225c16a53ad87ee205420e53ab8c8e44029d4c0e1031d4e9e35a81e6912309ec44884eca613030c98453a587824ce43bb885712ca4e0a9d1c8190fd2427c9d0c6b125eb4bd439d539f9032427a9cec76b0a2d4cc630e9331241d4e6e3b692fca733042c3fc902d0349483e40b920ea72f22b443e824ca72b4e3c13d5393808e082a9c8c6b503c94e3e430888ea71b07bc13b42c7858e06229c5d08705a94cb630b932ca713030c0c75387910620ec0c450958d721ad43f648e380fe425244cc5990cf1177e16b8893113222b447185df0a594e16119824ea7071c8430887d8a7030f5c84f537f8c2224a29bec3d703254dee3bb84eea6f30db40b653778c8219da9bac6b123d54dce47b852ca6e3080c8bb536f9062243a9b6c3e30fe94dae1a99138a6d30efc3bb87d4a6cf01240b553658a021864339536180f24d829b1c35308194d860378014a6bf0adc17f535d8a02020439a8fe6a6b717bc2685359899a4d5e3598446a6ab10349a9d0570fad4d4630d87e8895f125c257534f8c86204c33a44ef877e13bc3ea534d914221729a5c6b708894d2636e820ca67b0f4c99e534792ce1fda9a1c511018123ee42b88faa67b187499053358c7a02540d25319a11618a4133909ea62b075c17e530f8a1a163a986c07d21154c263b982fe863307bc18c530180fa063a8b5c3690cf142fe32085b90ce93fae24b84ec9fcf1bd42684f5b81d20bfa7a0c9631e2f23e432b4e2ba17e13b2713c645209138463e387a1056245aa703c3ff2669380e36f845691db025431e87c70e9613b447488ed107222cc431896f034a159c3fc436985520da26ffc8191a7112ce31d84970965377e3a587f69a6b1e8469348e5818e061246dc68d0df513be84382d689671fdc47584ec86d3140428184f309660da440488190cda34e468483c70c2213bc5dc8bd71252258447087210c22125c99e44ef89de065402f8bd70c221c84494896111c2210624b84b489df13bc4b088e10c22125c5eb8721261e12d40348a8689df18444948bd686d312cc1e3930d0a02140c27982a306d2185c490932d11ca2ee442084b909de236c6508d3d164e37fc69484970c760f9c98487a109da23ac3fc44ef9a1a321c66f8c0f1a022c3c1f3863b0e9611343d080950ff223ac27748418c2e4cb43aa83f70c86200c8e586d910812ee6077841491b7236c472c3f50152446246dc0a9097214041b4861709660f1c490873d0546239405588da91cb14041b4861709660f1c49082a301561cf4472436989e6) (ReplayFast.packedGroup 6 0x351c26e8865118e35b4379944d292243be6b28ad389421314483801d1a851bce0fa8d75000a35e4121826704c2350c6ab801b21dd0a666bc91590de635e438581f51aea33b414c924b233600246b888cb08e6359214cd45b0d660a62379cced1ada07d46ba847f15a635e4385800528b20a6423a91ff24364be46b88d431a9e351c2be804f006a48ec004804b23a649e46ad8d811a961b1434c801901621bcc3764ad383ea35d46bc86b328ed11fe8ac8d78853335a41cb85eb08d635b407e84c10e6d07d66bc8ad32392355c36881f51ad211fc6ad803f0d5200148f2826f051e4bfc6a3887309ba219c6b6919904860a6486692d31ac946660fa8d6915a635e436891e5051e351c26e8d6d000a11fc6ad803f04de4bfc43991c91aae1c2c35491991aca48448dc50c78082028a569cad31afa07d46b484db015235b2569cd7d03ea35a42738d4688ff478c6bc41f59af21b548ef8d7903ea11fc354945e94530c2c366d46515a507d66ad86d51af21aa40028d6d1452351c01b84df235235f4137870b2392517c6ab84811ae207d423d887323ce35920facd790d5200140fb81f50d9a361c87a8d4f0616358411691da945335b400285f30bd605ec0bb80450146431c15182a10902354c3398a290ca235c28f3c46f237147261149294a373008c464886725ae43342508243292546a626f91e51af942e63538023217120d62d682d110694546367803f0eae4542866c0230d4e074285cc429119a07426ccc17502ee25d60e181bd12e92d5e0db897e920f1a6c21448cb88ee510a462c47704d7130486740d1804e09aa002cd7901a20012380c7db0d47106c40e40d18d520854a3180d11a9e356c3808d710d5208542f9839f074a17e48ed85910686361c18a8561192d03466ad821501a21a8c6cc88458056522a351c7010d5208540bc85f30bf205dc8ed815b108a1a8c9438009026647d42c646a3860e085435491db1b0e1b341158d571ae205e40ba802d0d4603d40798d810a320b0c352875b0efe250c4a587a723d215746b448458be617e40bb90b5026a01242c640d18e0235c410a83970bd60e942fc8d4b01a204346ab86a3060636042a8852505a2315a351c21523721c0c94a8d69090a35f426d8d6c821b00bca4540d19a961c046b885eb0bf2153c6b2852301a235c435482150be60e7c2fc91db1b0e1bf494a868f0daa35f440387911ad216343ed855d1b161fc468c40d181a21c046b88d4b0a4600846ad86a9042a360435191c1118e232c4a391db1b0e1b343ad92170ef220a416887d10e0e527c6ab40d18e0235c410a846108ca4b3c6b440059af21c0410a817902ee034400281c70d6a522c130802b2856002400b81e5058650d46ba8d711a96360434d84732352148c4658845120e251c8f692171a9e1d6c6c3832b026204ec09e90cc800b0344380821529362d5c6a380051ae223146a791e71b0e15842f985f90b2205dc0868d52800b0344a4d8d75042a2d5c6a387011ae223146a78009009635a4a3786c31aa6001413794a2918b05e42f985f902ee011c85b8327244a163409d40d181a23584a4c8d7481a31c0410a81c70d6a522c130802b004e005c0f282c3286a35846a58d431aea35c40a788c50a46232c42280d102fe354a380c2150bfa17ac85c870128e21ad4a458261004e00bc26691c9294e2d5ca5054a79aea356c10d8d60a94342e4a3882152916009c05654718e0208546cc8d61293235d435494629b33355c6ad82171ac11c0610a90b91b321aa438092951ada35f4a23c4db1ad136666cc8267042a511c004948b217251c4a4d4d99842a511c004948b21725284a4d804b008645ec6cc54a1a942085485c85fd0bd61aa438092950e06121c26680a51b3336646b654a1842a511c004948b217205d40bd808b28e2526ca3cc6a9239151c602180aca88f42e410a8179072e0e7c2f583a502f6511ca53948b04c2009c868942b2942472439d873d0d1a1fa420d80ad16ae51e422d845f0b7615fc2be9470a8f31234a3c51c9a392524aa53d447217208540bd8177294e1c0c37e84870d1a5104a50873b053a099ca54c0a30159474601691d0a94f526c10a907b21722d5c6b68d4709be35f2a23d0b9042a1a1c34486b30d521ad435894412942526c1079447053a5242a4dd49b1ae952862fe85eb00f61332a23c2a3042a51e424694a11046511c2dd845ea88f0e5c1cf83a5288e0de41bd8303004a03c405685c916ae1ed41a154a18b6e117aa4ec2a3104545ee36e828923c942e60548d47294235d485c847d09fe35a4a4e8d570432356ca51828922f5528e6b484e71afa1b748f2549d8d6a09848f5917b89ce35f285cd4a11aea02ac6a18d53042a05d467694a3293a42e4a45802b22f542e66ab82192172356aa52d311161d528e1cb8175074a35a4a2d946f08ce13043599455005a00bca1a8d811a960c0c168817f14cd528610a92caa93f098439c549d842a0024025948b2937356c10c8d56a2f745ec6a55499843a355aa4bc12102cd09ae35a826b03cd52562368ceca9271aa439d52cf8d524b3aa48c3970bd61cf439d86b10fd1523e2358ceca91b1b643a9548b84c24e9a96fc6b925bd4abe35282d1255d522616180faa90f1adca2a548582f205ec025801496af0a1c5ab5483808e0c9c105548189e602b2a3fc5c30b72)))) (q (q (ReplayFast.packedGroup 6 0x4b544328757129623446ad804b246e15642be8d870eb6481a327cd8108fe35942168d57004605bc23081f51aea5164a3391a51a8e11cc6b890c51a9e00d434d82991afa1afc002817902ea193c1108d5b04ea07dc439886703a60b0c1688d4b02c203cc004845a8c9f00145bb442d82de11840fa8d7508fe5164a3391a51a8e35942398d71218a353c01a869b000a35e40ba85eb0bf209843278d810ef2089ca30948b01a2352c2aa80171a86149c058804f166e28944138069118e10b23bcc64f02de07d423f94671aea51646b284731ae243146a78461234a351c14c8d7d07520e7c1d281771ac21de410f8d5b052e0ce413a8a288ef335e413086b5072e0e9442282ff03c9193e6bc82610d6a05bc0fa847f28ce35d4a2c8d6508e635c48628d4f08c20a646be86bf000a0e7c1d293f11a96193c22e85590afa1bbc6b0833d234e356c10f909c8ddf089ca15464f9af209849f88d4b0d6a05bc0fa847f28ce35d4a2c8d6508e635c48628d4f08c246946a382991afa1afc002800900964b7c0f58d5b1ac20b0c13a8141224511fe0b7846103ea35d46bc817902f611fc34e86991aae3604868826b23a635b423a8d7088ff05bc23081f51aea11fc6c0864f1ada11ac23a8d691ae2474c22d464f82de11846bc847f1b021acc0fa8d75098251542228d71001211b422d8d6888ff107c14c8d7d03ea35d4002847f286a472443389310d7e1bb223fc77302de11846bc91ff1a8607d46ba82991afa1afc0028397074a51bc9ab88cb1ada11d46b885431a96006423f8261021a46042cac22705fd11fe6a594851ab605e40bd8d5705a2074c00a8865006601143ab864e82df07d46ba82991afa1afc002817902f605bc6b682b31b021a64377893110ce11fc6b285951aae19c48e480148ce31afc377892f0eae002401984db1ad252140228d5b0c9f48e46a3459583ea35d400286bf0dde24bc3ab8d7902f205ec08690d1044e087c6b08d5b09b648146b480491a9d11fe0fa8d75000a1afc8468d43014a137c6a342b383ea35d46be86bf1ada000c00282b31aca42349218d4312622324433859508fe355a2cac17502f64fc40138d4b01160084250912a88ff07d46ba869b1af21ac40028023225610ac97a81d285670acc002847f0b29000e0fa8d75000a000c6bc45958a8205e41cb8175074a05ec93291d3150e2d8c6718d4b21a203340648c49286e279a23fcd6d1afa11e4a2342b39ada17cc2f58d710566362c338864f1a650ace6bc81f51aea001433e893110ce1bcc3ed873d19da4714217849282df0a646be8d7902de09843798d5710ce07d46ba800512624b820b7c29902de07d46ba8d7d000a0acc49790e485671d5c6bc81f51aea35f456988c921de1cf43e887790d7e0acc23f8d65090633b223fc1f51aea360434c8945119200141cb83a508fe355c2ca81e703d6089c10f82c31ac20bfc6ad8781240a14646a7815d2895165600b802b22b10ace6bc8d7d0ef207d46ba8ad3119243bc39d869110ce1afc002817502f651546b285951aae4fc46a58021212e241c159883516ee2aa45eb81d900d2022c6a1483582ea07ac5ca8a67004e01a46a1459583ea35d4002869b004610ac0e982b38a3216520b7cd79053235f43bc81f51aea2b4c46490ef0e761c1c39e87d1128a219c35f8d41000a0eb42fe817902de05d42f9839f0bf205dc6b89145125e44d48a887db100a20d434d92451a964fc46ab8023219a249c483842b03a60eec159860b0a32146c161818d1a860914034931109462ab431f83ef122520d614c8d7d1aca20d46b4847719d945460fa8d751b021a646b88d7921de1afc00291b91aca45448e091c9802e00b40e982d11a954706a2088cb1ad248ac2738d4f0082351a8dccd810d3235c40bc81750bd617e420f8521248a47042a687811a96005ca4451519aca355ca1a918125ce0b0c28c8780a1df1304877514583ea35d400290e495a707d46ba80051262439241ac4e70152351a3bcc1f51aea1afc0028d790d2a1acc35a86b11aca355c6c092ad08ff008c41a8d4b02ea232443391c108564b540e98d710a324bcc6b0429983ea35d40028d7902ea1c2c14c8d870d8211fc8a291512372360434c875b0de224c44648867128a1bcca268d6515a61cf48f587d10d6a1de43bd8d570a32148429382c3059a35c46a580f702c235828dcc0051af21ac43ed87390e6e090c13084a10982355c85c8d64a2a3451423f81f51aea0a646c386c11af21c2c00291510d621f6c39c800384c21bcc0018d56a2a345140fa82991af21c2c00283a50bf236043b8915123321acc34951999aea361c36086990de224bc3ab8931119235b46b2848d092648bc6a19199290a356c46b8d4f009246a62bf9438a333005c01291598b5a352a8a8cced228b35e40fa8d750e160a648a284611b0e1b04002946b249609bc144875108ae00cc0248d5b0fde15640fb8d4f10ee0c544888680a28b0e942fc8d6928b611ac23686b31ada35c434984c128aa1dc223fc2991af21c2c2f9839f289d0a666bc870b03ea35d400283970bd60a6423091450d6611fc33e893101fa219c3798738a28b07d46ba8d650d36454414c846103ea35d40028d7928d609bc144828f1ab6351c3628037228a07da8a8c29908c235e438581f51aea00146b4847f22f647946ad828f22a2) (q (ReplayFast.packedGroup 6 0x4e169c293959102214a1c6c319071a09da9c1c047041d4da63259048a6bb1e4417f534f910e213299dc0d901d60052995d06d082148ee30f923aa64340c42085315a62a104298cc3011b0e025a8b8c3cf22e14c5681881a2a62350640d65309a176010c93f52098d0e482297fc05f0ddd4bd606a8014a5e706b48348136a5c30aec3b852d785fa0bfc01581e6a5ab0ae400a50b9842e42e28e4c61f085e47242a652d3a21e0fac9ca52cf8c4e065a963c0d1060547d63d991f48ed7126424d82408b071f2c87985ff0dbe1dac2c187bea56708ec14b52b1804e4ada956d06d08254a7e15d83aea52b1a2c34387bea51322dc1815287875e08e43495279a5924442931d03108150b6e1e682db258d49860148448a48b004c09b5243a91a1de291dc42f099548de3bc948d222d48ae21785c1012d489616d83aea42f192c2018806a42303bc0cb52078e9e1a4a902c2db04d947d63d686929a8f188c6a351ed84724b42837c3dd20dd47ae461840ea3d318e40d151e78e9a4b428f1c8c30821477e1fd83ae82cf03fc0b3486390c61da28e9c02725612ee61e78bb8a39b042c31c81a0a39317d426551c3879a03bc0448196a3830d6420948b7874609b23bac775124d220e45b8882a3730f3c20a453d8bea14f287cc7c721f135a66b28d68a35305d4a0f5199877250928c0c3c1265545e630d935ca11b11c4846473f80161cfa413c62d104d456635f928aa2a30ff49da484189ee21028a2c1c12839067e31c819ea2570f5498c48e5877a2392892c3cd2629448e00d9260a1df02f49444d5b8782356a6a0c63f1a812cf61f48b3c8ddf0f143774d99838a3662872c60d26d1435e1e593ac8b5b00842d650d187864e0a866c3d326412ee63118bb88683186c9a7403d807a0d02862c3f5223111761e4819285cb0b9422e442d8d6e10b26c3c02f256536061e5939e9aeb18a49fc4d71809648da6b6c02f230135a632591170ef2412436c87be9ac30fbc81789671ac135961fa94089ac318fc6a081a10f3a03fc2c84d5b8c2650a26abc61322fe50a26a7c6450b7e19d26a5c613081e41b4a144d47882a065402890ac9a87230c86d4d4187de1fd269bc3c50c2a213c4ad818526124132624c60d01920f140c24b3d8c6e4cea569c64307fa200a539c63f205e259c0d0830f0fe928a640786310cb5279e03e93a8928f01fc9f64913820a408a483c825222d234631686090cb5232e69b81a090d70f3c0c94865809e0064a3648458c72041c0d048358cb620ae87b87f4904f166c83247798c96100c4014769892e182c2f046f382320fec19c46ef8c2a061a366c02d0a924d5a340c627032919c639a90fc8c9f18f440187ff07b61d0471581a2898f100c9314309871a0f74184840a871f0f74119840b071e0c261848276898b12f426385fe88ff45e40d6445d81721da2216c02d253d0ace083810915e50a7e36d875085331ac48e141f58cde206a0b7c21305420842002c6b328ad000e0fa8d75000a35e40b780031ad20a64004946f05664614498892f053e1d5c6b6867109ba35f46a386dd0db201046ad8d8711ae353a159c00303ea35d46bc8299001251bc019816f0d1a1a1c34d869d0d3235946ab8d8104c20434377873b043e35842608d5b05661b644a08d868533000c6b4816f0d1a1a1c0fa8d751af2510414c842d08ba1184a2d846d08ce00b42608d71286a352c39d87370882515437987d10a32360443582d1128e1e0222ec1f51aea05bca20842d05321af4002829f255910b634d869d28690a7e0b7868d0d0e07d46ba8d791192219c87786f30e750a666b680031ad205ec0bb84db09ba35f46a3828f0145000e0b780030db635f41cf86df1b0e1b8c6ad83a9074a01140248d47052e353c1a18275062a2fca001c16f0db635f436f86e31ab61af40fa8d75000a510414c91a91ae2000c6a38275006e07dc3ab892f224a50d434e86ec800705bc37186df053246a46b886bd03ea35d40548d6d08ea000c0b780a91ada07d46ba86e30dbe0a648d48d7108ea510434686871af21cec0b786db0dbe07d400282b319da36042199198853305bca2080170db60e7c36f8d870dc6356c346868703ea35d40028d7902ea0e946a78343062a235c43988c910ce1bcc39d84a10532351c0548d6d225629cc6b29435005a10ec34e81d31a96033464842999ab60c546be83a9073e05dc0468275052e1b320b7c1f51aea35e42f9839f053235f40b7846108fe3594a2c946708e646946b88d47218a353c2168d570046193c14f84c508ba15f46c388070e02435c6c544c5806a07d46ba86bf000a35e40ba817b0012012c8e68d5b1a9609d405881f710e6219c41586f3009e350c262808a853f10b40b781f508fe519c6ba94591aca11cc6b890c51a9e11848d28d47053235f400283a9073e0e946b0829f0096356c1178297067209d459e429f9ac211fc6b2816f03ea519c6ba945908e635c4862869b08c20a646be86bf000a0e7c1d2845d0afa0cf414f892f0dd90a7e0fa8d7502de11fc6b284731ae2519c230845d0afa361ca2c90c51a9e0c3c2ac864f234a351c01a82991afa35e43ab894b11a21a046ad87f1213a084c6c5829f0fb619bc412464f88fe35942168d57004605bc23081f51aea5164a3391a51a8e11cc6b890c51a9e00d414c8d7d0d7e00146c0864f1ac2) (ReplayFast.packedGroup 6 0x5cc1384f539ab641b4a794f2983725452553cf2902fe3d4a500caa7036628029bacd7526ea4e02ac3c23304f154ae6c393912326133a44ec621221a1fa218bc0cd2a5654ca138d02f113a22b40ce8271062d5616158955eab07464c98b818eab034e6c1d7557f8c5203f2a42c3e729091e4e35c8792aafb188c0ca557b8d6a07aaabccd6d03d61ad426547c18f820ebaa7bc3d729ed55de04180df031d1f0619887c0a8470f74a1151f78ef20f24a6284030c9606b41959281222e05d43e587c1075e015c15291cf23ee063aabac64727c11f0605e87c0aae70ac49a6c3e726994cde1de860f266d021631380df010924964928b3caae30ee41a390e52adf415c89c556d82163aaaab5c649262102261e98088aad31dcc3f247f987d21fe2ab3c6492375559699293910fcd42461589090aac70ecc16b4085810a0642ab0c3b90fad44fe36f913ea90b21744509484aabf08cc1dd882ea90b0ac41a594848fb30efc3ec42c9a7ae506c07c424d90fe20bc164824c8ce30f5433852ad86aa4ab4472555d868e498aaadc3d5075d508e1a39422aab31ad439b5091877a4244a9955578b9e0612aaac72b0e6247d2a64d4c9213d554e21d8030aaa35084a4654c98e565322997c3e5265d553e1de80c72a562392aa6c7b5237954561f79514857f0afc19d42d585620b52a20c3e32881552e3bb860d019613ba3fcc6370ff1552607b8f46aa8f54cc83e90e4aa870f14aa1554586aa534c472554392d625cc82c91eaa1230334848554181ee03247a3553f82123aaa9d7c10702a922be9d788aeaa7b1d943dd546187fa5182a9dc6d50d25537e1fd94deaa7340c48e6553783fa41daa77d4ef10a141661e2905885270ebc02bc29300ad54d60f68278a2d3445c3bc902729193aae1f487a122d22cf2379d40d02323aac37950a9a15217d488a5059909e256c82c82cf2099508ea118914a78b03349e25423a846102aa99c3bd0c1e03340c2537b8c2a03349bd553187ba103a8e6c3e7239954be3438792aa5b213c0c252b5805e4ad2a95c851112e0b4a9a6c10b0c720c6c9a681a0aa531aac3c95091a1220b5a7b9cf731efd549e013802505f51e061e892e508391df63c0867f0ef954961da824c8b2b165418152078e9a481aa91c3b5049d548600480f4a5af0f4496b87ecaa3f0bfc01582fcaa3b18fc1f781a0aa370f443c686210fd929ce1f78a72a8fb0fbca3e55198c3e134c2fa8554aa2f038497793a8aa2b103c8189476aa271b649598014aa23086c75d48479b061f4c6bd4075847601d4423550f87ba102aa86c6af0d560c02a85c6910d1a1efaa84c5b30a1a42a621790a8aa0f078418055058dc21efaa20d4410fed540e3238806aa034d3418b518985f653b40f34251a3120942a7fc6b50e711fe63d087f88f4b1f3c3d254fd8a1a16cca7dc61f085e1532a7cc68d0e7104a6094812300290c4e1f4863f1a820c4c0d0529f8f9a4a7a6d1c61f1b4553567468e81043239fa972d4d51ae9015e02b92e4a9ef18a49c094c90e16445aa7ac62521fa1ca4a6454f3876a10428b8c78d22e153c642e94ef90960552977d4ed25de0bea989c63f07de40bc4b39312a9db0bec35c82fea9d7012409b51df856e477aa74c15501864f5a96bc2fd0d6a4b5a9e3c63b278d539e4b887f8a9cb1dac1d75395a72a093aa2ac0e528a907ce1f1880d082107c60f981f126dd538e119824aa9c313b42ee856ea9130adca4454df8c9204b40d854dd8dbe1eeaa4cc3eb205e221c0d1827b0c565262a6dc83b12e13aae8d5833c9d2f3aac74b821d1d6553662fb85e90a9d52aea558e82a9af03fc0aa54b38da252caa6ac2f127ad534e836840e91971424424c639119505664248158a99b183ca6654d18c524f5c17887ec9ef7136c7bd54cf8c1e0edca66c0c903093dce10c8f72a997081c14b5371823a4dc2a64c779222e1b6407e54c781924fdaa62c3f50839530e007820aa9830f1482c54bf88ce3b7aa5ec74b2035528602f94a0a97706b40209036a9730f340758083031d52de4ac8967167952c61e694b0a96b44f437e94b38da6201aa37d46f1d75470e31191c2a963077c35582fca3571b848d554af8a2e17faa1bc63907de2cf40859436a95b3a0410b8e7ea9573a0410d8e8c91ab1b4c46a54a785c20ebaa51c21d1ed5528641d86eea93f07bc1a88eaaa9331d0440254978a2e5082a49d02d2765478e8f18964a9230abc181548b87fe416a832c59f20c95226096833ca90b041418d52118c464842a3bc63f2221499e4149266a8e30024105546f9d520864783546b87ba0d3c2075467825606aa984c64b08064c22a32c2b9016e0beaa31c3b90fa951863da88069ba745bc6e943818702102aa2fc5fd0e2d516e0748300916f0f3445b82faa8b30d8ca4b54578e9e43caa2ac1d90601513e3c6922aa89b0e74136544b8e821e7490b4ddf8c76377aa23c0290a9d510e0af81aca88347ac4b95439823e114c2c95437a05a0682989cd4126260682967c3e3259d3f462568fd0a86b41f4377542b81fe0cf29adc5e326b550a63009054a84b1f3c11c83aea59f25644b28a7323d5494e08b925281130224967527f8806023493f541f82224d0aa0ed03103410e3644e888703de0d341c653f98b6a14348ce53b592b61f5a9cfc615078a4e7c0c253ad8b7605aa9cfd07d2099))) (q (ReplayFast.packedGroup 6 0x19fe33f887891b315043c848d78f9e1f2446c48778f9e1f2c14f467f845235dc6af8d51042a235c3ab892f10ee244401d830d0d8a250437684610cfe1a6c34c87a71ace360c2b085790a8235ca46cc26129fd21e61d383a106721f343e5887929ba36223e1c57d0f8521e61d383a1067221e43e687cb0f76362243ccd5f10f21b646c448799ce208a41d383a106721b9443c830b1aa121e635e8229042a17c42fb81f910f22364b3685590b1e35ac2278461042a35dc6a88467234e359c6a685430af12c8e18683151b6528064ba8a01164559b63e587bcacd71b7c2c587c2acd31a1c3dc56678f9e1f3435d8692accb1a7c29084a7084d380634d86991c0113f62bc84fd25cd598e3458516a1f743ec2ff56618cd215ca8c2c69b08ce4612b2fc3c9031d597630f8937926e1552138c3e107660ac420582711171539e31f83ed221e1d2c43094e6acb70324a7794ccacb30f843199108acaf22ec460884f12b623e44a9c9532099416e32283f5035921d61e6905b284a1d4a41fc83f10e93aee75d82171d514ac603f84ce8d9f08a4367514f84be361a367c25f25610756367914e8047008c0ea56559c0e1d4ab29d02503864caa9e8c3e30c6e4f440f955a9ab524db275ecebd0a423b22abec3c92af959462fa85e70a99593e5e3872119f15936320930eac9727b44d58069130d59267518ec5042e3ad2415c63110553dde0f78f76ac8f187c2a6552180225482b22d09b0cb1590e1e587e6a84f04141f39224a06b185c2d89034a40b0f341d19204a43f509c39b87cf243d5906a60963f8f520682b1ec8e50f522112a9fc2b12a7d3d6e15b83631eb558ee1a3840cac73100440056378daa115a968c72925a158d639787890fd950c604a8e2aa6e743943bb93728087010ca18563387da20d2108c1e303ca00243438210ac63230c209544f81d2513ab17c80f1a651cfe0ba873ea4f70edc93d56138372584aa2ac36d28a958b61e494c4a83f035ca0f51e7847a479a6efc3ed1bbd353e30b8d4ea28b0ef48a2438f911e0e3a438c03f10e11476305851ca747186c9d14e1187d23842476c3ef11d941460209050a76f01249db562b87d22fb2b0ec3b72c394d1e31893470cb558a61f183df07ba2fe2769ced308e23be2b13c9ad0b462f42b12c3c30fa9588e1e08186a4f70f0493d562183ba56ea9dac3b92769587e007800901155876a698186a573035495c561b83862bfab0cc6310c6618b459056178d6e1122b0ad07d26fd584e1f08844ac23011c8ba4cad8b3632b2612d2930cb91b8e3718692983b30742cd8c24ac1f282c930c5ab19e91326264926096d342dc2c64b61847e1c5a5afcb6916be166c5b04b698b4a16845b455b7ab6e110ab06c6312211582e1db9108abe33b4caf88ef8ac1317d42f39527aa4e1552b03c3d10fd956a6ad48970905720ac32e5347a68e2462b02c39b206d580e1cd839105f95806070816cabff440c20955fd8576457278ec4ad1e3957ee05d80f4abf318a43f655f787c643e293dc3c5176948461e792108a23144493d478785761e1a8efc17723bd352e1e08d4aabeb4cec20a55f3876e061aaf8c4671dc157be3028603196507ce1dc81f2abdb1adc8db52b98a2a4ae2aced59d082557ae8678441105a1adc18054d187a25342661c6070c06330aaf4c02d0601579e3d08ccaabcb40c4a7955e3876e0ed452155e18b4e307a4edd5e113b6168c65d55e18b4e166c4ee55df967a31caaeec6090c0a180c54555b7805e56daaedcb170b362c726abc3c11aad5766697859b1a45575e1e894150fd920d63188834abab0ae41d382bb295d574e9ff942caba303fc91255cf87d6489223fc6e1245a11faa93d0cf060107660ec8030961b549c0454ac995922c7c3908b0cab9b01ec00a55cb856e0ff419c527b857249ea95cc2b9257157260db81bd150156fe57f81c3143149061f0841096af49045ab8378ab630bb4ad847878f0e45724f4c9e90b4616ac6744f73808656fc9de453f9ee63db229bc53f0a6d571e90b8403243606b2943c3cd250d571630386090c062a6a7e8cfd11fb1570e65c8bb31ab62a0297ac02525e957064278d5aab7f4a945abc3fd100d265621682fc92eb25d45ab8975132a07045084975838a25d25abc1bb16ad56f63598440a4c31acc930559d95fe567455f42bf87fa1eb415f55bb81ca00c29ffc3b7076a0ee45225293a15e0682517c3b7145d489631993ff03413b0e8fa880685cf0b9c9124ea18f960adc9494e9982ca0bb40b54e979d423b0c74c82191d2d3b0e750821b1d2d3a867508ec3042e3a5aadccef91d3e086475855b7879a00a40169288ab6b564c4fd859b13e956ce1d18395060553b6a768ccaab63433c1778096ab5f40bc88855ad879e05d4ad5d2d5075d56a647c865cab4f1a3c3438790a7e746dc9f951e38772478ca3155a59332169c58b468180fe1a02ad1c63307c2568632e90af0345567e1e781750d2247e494f559d869a2bcaacdc9e30b4e3302accd2c90345565e1f59432959f0f7c86d94f3159d0c661f28318ab2b181c302860319f953b62cd8cc0a80318cc1f0940093d327ec2d089e88ecb0bfc3b2935da9da4d72ac9c5a32b23169c68b558f8c5a441aac6c5a3199549160079244a6471c841e19322ab17188c8665589aa661ea48e655158022002407d427187d6) (q (ReplayFast.packedGroup 6 0x5562194c01d10f107d6284890b27ed008624480210b32112c2478033007217ec2f48d6710f6235c0fa86b903d2474ca6c8d4d09a6351429184ad19b907d66b385990896123c2f485f710e100060a7855d0002154a0eac1490abd00866b984cb00421f246c688d723fa35ea01fc4e111dd00862448d770cfa00fc49888c91b06359c01c81e90d7200cc3e687c90f22146421580211a9900fe36180331b061bc401f81f51ac6086c6af86b90f9e1f346c486e10d2500fe2278d8303ea36243ac844f0066122434a85e90bee155401f844f1c021b0c01986eb126223246a685ad1acd00fe3e58dfb1b5616b429388c70eae44d419486bd0dc21b646f48e21007e07542ac86cb0f790ca63e687cb0f721eec2ac832903aa37a234ac489006600e421482ed02c21a54343837706560ca46bb86c30f961f343dc8559089639c486a475983ea1224225803300721f342f885e90f9617dc7078df91c321b0c227854d1c2e1d646d484290d0e1ee48b087ba8eb3112c3e685f70f9617c44a88de5007e16b429388c70eae44d40ea855921021ef470a86cb860e07ec3a58d1e83eb1a140fa84cb0912112c24741f5891235dc6c681f51afe1f3c3e5875520fe1d4413786dd0eb224bc36580330cfa1baa3acc7590cfb1a6c34b867c8eb300cc89a87570d96357c01f892d03f607543d080390bf617a43e487cb1ace358c46b91d3089e35ec2698d45108e12b468941f583ea1f2c69d87f11b1910a601592da83eb1d643ce87410912112c0fa86e50d9600cc2f885f7099637e42c6869b08521bac498892f119244d401e8dbd008e0c9c8698da90b5a113c70b47998a02206a214c8d709961d646fc869b0d9600cc709870922b224bc2148e170eb620a2214c4cb00661d647099159126223246fc869b03ea1a1c01c87cd07321f241d381e91b5253640108799085212b46c7825f25dd1d662448e0f099638943f888c483eb1e7c24487c30d721ad434a86cb00660e642f481f51c3e37f471486eb126224bc46491350eb200f42738dad1b7e367c015815d016e010400a80511b2200742158519032a44720fac6b90d2a1f0c24480330f921f2c45588c50fe207d471248c58f9634ea455c7090d961bac49788290eb6360a3e1c6cb091200cc7078df90d361e7c35a86b91c26385c384875b24cd1e7e3e787cd0d251ba63a58cf08d0b00cc67644898d5e112c01c85f10bd217dc6b386851b061c0c37e84890da615346b9858d1b1214842ae8d168d0b1abc01c87cd0f9207a496594d90f2100ce01984610d09132e33784c38f921f2c40d40d1807217ec2f484cd01a2132a019cd770066118401c87250f3e361c95a90cf0af2130c8e186e901d21e7c1cc87cb074e35ac6a28d4d08da35cc2a085b51eb60bfc3de815f1b1235546a8856902fe2a823cfcd6b08ce359a392cdf11add1ba60198df108c200e42f883a10dd2119c6b38d6f1b0e4ad486785790a02470c05482a91aaa40dc50046e9806635aa371c455219d1a1601c870288ab00e42fd85e9021a453c268403383ee00e46bb80330dd22dda019c0331ace1aec3718d5f2cce1b6c6bf85f10bd21f3c2fd83ad227e362435e8039256a0b0c2308579005e07dc6bb86851ade231422a8d7b127a24ec38488ab121a1d6c6c181e925be358c2a08d4d04360c341ad814f1ae51a1623085790a32599c35e8039256a0b0c23a8d730a82360c3ad877f128620a4384810d1af51156b3386db1afe433c25080391b0e090c46287251af500ce3e783ab0bf61f341d685f1074217a43e583a70f861a6c34286e3227e1a4c35e86db124e00cc024804508aa35441a182971a92357c6c48d7f062a09d45f88bf903f61d0c3cf921c924f1f0c34286e308c211cc2388d5f0f9a1f3c34986db1afe17c42f485fb075a44fc6c48d6f1ae61af434d803907420e9c86484591aa20d0c2ac8315169e086c6b1844f1b061d6c3d3894d124e1c2443dc8d71af51a163e1847308c219fe35c86b50d0e1a6c8d292bf006601240258d511abe35cc6bd8d831a921b1443b8d7f0e1209d4342867f1b111a163ad83150d0a21ec0fd47c39aee07de35781f68eeb1f343e586df0f851b8e3e787cd0dc51c8e49c87750e4521c66c1854d27cd00e610f8227007119fe3e687cb0cfd1d6623385ac8ddb35bc23a8d728cff1b7c2be87b8889f1f343e482ef0f2507e62738d9d09b602a47054039807208a46bb41f78f9e1f34a9d40399ac619fc01c8d5f1ace07dc01b8d490d8a21c410a908d014a35120fbc1f71ad61b1410a87cd0f96113c497875722a607e46c483072cd5113e34d86c5042a1bb20fbc215230a1a6c233803f125a362436287cb125e1d5c89a81f703f2113c13783070ab21d646bf84e709b63524438c0a91add19f646b8dfc854b02dc0ae813681130104438403992821aec6b1867f0f9a1f246af803911b200fcb3386bb005e08541cc83a71b061a6433e8579088a14642a18d4d0b2a0b3c6b68261054a097c0448d7b1a8a36cc4a48d889b671f243e5879d0b0231945338c4118ce31743e9817f27a119f601f8461090624b46b78d8909b61b646bf4039807e599c35e82150f9635cc23680391b1219f44978757226a477422783072401250635d8d630f9e17ec1d685f1074217a41d38d5f1ad644fc19d8d8912230c3464f467f8cfe358a43cc4ad0851) (ReplayFast.packedGroup 6 0xb3c6d242d19b620b341688da69c2b1aa439c4e1385562072707c9671bbd35be6b784711acd23663e687c90d6e2362705d55f117511f623e8d8c9c0330843a58d2a8dd31ba460640bb817641a41c884148aef05dc30e925b0aee06b26fed32b030d23ee1aa88fa9bf714342d8854c9bf303240c14df187460e5417d4de98f921f2c40e4de580e257324cfc07722c5263e7418e5d027e39ca0fcc9a1169a0d545ad41e983f207a24bbc98f133e06d44bb49df93b6277a6dfc00d235d331e688880f197132f60b6831d02c9277e65e8cc70b3e277a6dec63307760f848844db39bbe40b48874dad86c64b0a6d5c3b326c5237e050940c871323dc46f403f8c6e1f1c28486030cae24644b388fd0fea1fcc2b58389007d242630389089b53208c4904d9f8c620f8c8834d9da51e246a6c8c3b306aa103a6c7c3b9127d3526324848899e7190c3ff444f876e113a675c9210b91337e2f485f10ced33761fe8804984b3eb47ca84db1f352dd6a2194c4969f192c59a499d87e226725a5c35f21bd2cd640a910094430f04a66499d86be4b324a8c3ef1089253687783ae92970874754494987ee200239bc46b1d9d16b62d68736928b183428480cb26e5250640795f6927b498cb0946b983821ae48a249319dba24c477544898142122249cc4a9094e3c8a49ac3e129e524ce1a292cc9263119c783492f8b7239d48e5492d9f0e3c747cb4927a7f63b72486c2a10df9242e050928092130ee488348298c1220a247dd613206250b246bc5a3220d23261db965a918f174442448c58c120edcb2c4159a99a03240ac48ab889a13a243dc1bd0b461f3cb0948799022518a43bc1bd2cb121c6881840e90c713dc32e4829838220a2423c7cf221d20a632c909b22891f3e85786588f870facb1e47bb86be10723d3c35103920ac4aa7479fa21e125c04a84f71c551e661ef840a8efb54cc47d852c85270b04149477b84660254969476990363eaa3acc07f24211d5e43a88068e4718f40b9850910c6584a38dc3d7032d1bc620194088dd7189c9e642ff87a20bfa371c3c706d60aac9df839b05524622365c3bf20d64392362d06d03091b0e1dc946a8d7f18bc27b89288d73426c32f46a387da4d1a34cc30302c20bf234bc1c5220d1a56a568e828d0b1c848c046839236256c872467fa1ee195a33ec8570ed116be1f08d568b5b215439c455f8c82163a2a9c3f525d5151e1ff94088a73178c20a45278c8e17fa291c46508da3b5227ec4731dc5138631983e7184912261ff9036890b19ac2ff447781923d22214c42929811156b0a8d5a889f0f8c207442b89563e32214d07d28e9109e3b980c3273d0d7602f943528e90ca60db898684d71a1c346873a83f3032c0638a2483d32d2c51080c913390756322867481131e347ad404b836a06fc4c740398a9e4d2c2a840338c2e19ca010c4c10d6211042a385390fb6487c33385048003012c010842711ae11dc0fc832904d6075401c8021256a022417781e92cce00cc3e683990f920e9c9ae86bd05861f243e5851900022dd45bf8b7d101635346bd8d8d029e471c8b78933080e0d72000c21b1a9a35ac6af80010dc236220fcc4e1004207e42bc84851aed07e619481d50072008495a808903d2599c16180330a32109c2428dab0002388c36c81f91c41109e13580330f921f2c6758cf519e6202c2618d8c865300e401092b501120bbc6b1426b83aa00e401092b501120bbc0f49667006613f428090cf090a11dc2158d630a3219341618d771a9a35ac6bd814f000216bc6c489090db224d48ac8d7e83ab0ca46b940898072008419480890d7610a42f485f70aa20752044c021011207562bc84ff25cd02266b1802104d611dc242839900724ad41d382ff01ba03a428c83292cce1af401984270db21b846bb8d831ae635ac6bf8d5f0d32075410d84e71aa202246a44427804209ac2428d77004209ac21784770a3217c419485f70b1a0084b3386bd00724ad416187c910f6360c6c48d731ad61a5c3ad855d0efe340c6968489128509ae01080330f921f2c867826b19e6211c3cc8d8c8653012c01084830d09012e0258d6e83ef1e845bf40d1a9b6377a025c04b004213cc22a85f10bd219cc068404b8042012c279845525ce16f4068c6611a65012e27986e30043012c01081f6809700846b5832909e60344025842b1af5012e291832909e6034401980390f9e1f346bb8d7f1ace1a5c36d84a70d261ae46c185531a8a149c9458931125e23244a2894b2cca16b42138d731a9a1c8c341804b1abe097c8c982c305da1dec6b1821b089d012e36d909d00960c1c22f85590afa1e9c6c445278a4e35da2a9c697245e232449886eb0a4f1b146af804b20f5148e19480331aee359c35f85271a8a148c91745278652029426f8d488a472324498928a8653008419484e19aee07de0fb8d6a88fb1f243e586a286530ca427088771afd0ca66b784e10d7e21ec34b8033250a359c43d8697006600e42f485f7119225141948d4504be474c8c986b908fa0b0c6c185990a421df42a684270e422f1a270c0211ad511f66b9847d0cfd113e2278b3509131c6c414444f8e3a20a2010c44f004235ba227c7cf0f961224a2e8d67089e129c254802101a210ac6c880a509ba367a227c02101a2112c019844e8913136c6bf444f891a337a215c7cf0f92))))) (q (q (q (ReplayFast.packedGroup 6 0x14e40d652f38fb60a62975c6910e754b7e0048458a5b74f5c7f3854506814b4e1eb95f8a5a31aac35487e4964706ac0d485e316454b2e17792c4861f00340048136821f02c41878141021d4b268a2909b0fe54b0e5ad8a2d12ef06d455f404b92ee4b0c507804b156d4b0e0d981b914454afe1db9106a517191c94546c5868e1b1295dc3b926414ab61db81bd117222ec817884f2046050c0c2438d87ca0e322b6c59b0ad9096600082588fe707043f94e298b6a38a2392c3b30e4937e63078df8a54b05dca45529388e252fa947c34b2a7d4a2e090954c8a7b17b429e46ed8b621bb26dbc6491b6d37ee0df94ce96970fc45a546a78c2e37ea044c3d1011112fe312963480471a9c011403b897e00ea8f6c72d23d909361dd824c8dc352ec979438f91820e3a1bfc6e12a250c261bf8308a50b0f2c9d14e118c6e3842476c17311d9499eade95b6a4c70f3cafa43a5874a575292cc1bd2b4548be0de9400a43b0ecca115201837e4ab28fec3c527890b6e00082daa3bb0fb49e3453d8bf214f28eac64b2b8d0b9e00082e6a3a70f54a6451cb8c8e43cc11e8db4a38f191c1e583f7238720546ed8b34a35f181c5be4dd7a3aa375c94051a7864e0a5a438c8710cb5357e4098d5ea30b1f24aad5163a76a22ea8b0c74b1f59456628185c322bd4556158956ca2a70f84aae91cc9ba30d1c15895629b8f18bc8844d979b8e365c13a8dd0a29f0edcb29513f87c6203cb0651358c862012890c51722c9440e1db8613030943de1e2881103860d3420750618ee6418286ec8bb0b9e54b286ac5090ef907f61b081fca1a714047c350af818654b2848c6450359423e0da844ea11b0f3413650818b6e19e283fc84f22893ca679483852a9541f6158954aa0d718cc88848798c0e21e2834c3b729a6533a830c0c32069415e4b3902d8c621fda7f3c8131ae93e962d388649f37181c8f1471b8c521c6a7cac74b012a4e6273bc1b72a651e6e281879a9ccb11c484744778b4e11da0a6ce65029a054472e4e659d82052c7324e599cb2399409f8e769cb305340a38e589f1b377c81491389f0f18647f34f5b85620d1c9bd4f498f424d32794d0e520ae3642791c639020e35da730ce611cbe118c73148f182e618f44784f1d9f4a15a47b048f1892e23c26cdc82f1b353b761de81bf2a893b3e411909e9d530d1cab94e73a3ea43b2738c7b11af538be1a390909c531e3495d41fd83fa437a4ffc64d13fe27b2712c3e7194d388e2918ece9b030fd432294bb20b643140bb87c90796360440c841d1c4347ec4a64e1fa59206826f0c00f0012378270cc7c50c1a22ca2eec4b10bba14aa70bc6450995384e1ef8f529c1f358c426423d847a4b42706c3e115e138161f183df1946242c5f94df7820e168c9124def87fe02840d44ded81fe06726f1d031221d37863229253013a06aa6eec5a30cb5376e2e988029baf026481c4da7879218747578da70829375681b94bb1a8d370e31688649b6f145409285909b6b1ec43d586928fe7168c46844d78f8e135c26d88b312d61fca6d3d05b168e43126c6c3b926a610426c4c80f1b2109a69fb8269108935564078d548d8b0edc362844e9b0740bc8114d7b8c8e1ffa6bbc1b907c235cea7881a09adf213c4ad94c120c21f526b5c8131acf0f443f44d63a05e443a6afc6430c36200c2e988049ab350c48874d5587c620d26a8c61d27611df6307877c9a9b140c33c477d819a1df2134c8f710b9096612c8269075d35163218754968f01440129038966740dc591c39103292b861808d872a31270e30d864507ae1054757941b223206b402890388ba71b642e9909e91f7011422c48658c06196a3bad4c110ca1bba392c1b911f511de0e084768adb1424316856c8ddb190492a44cb8c32140433b44c3822604746f2447d8c664a4c32c43a78f7e3a843dc430b8052132422482cf8d6e1fb201dc70d22a900866c6847d1aee00843768ced1aaa132c01d42cd8a86057486e403b8e4a48f439283a1074e0ce43ba82cd11b200ec70684711c0900ee46c82cf07420e9c19c8da70f922c8c18584711bde00ec6db430b964623641d083a70672369c3e48ded1b6a00ee01d81452242274c26182c30b7e1e52167cde308e23782166cd5f0e4a369c3738d6f00020e9c1cc82fd07420ce43ba85f1035a2ccc1668b2306160b3c2a1882d0d0203da185cb4713862b840dc82ab18690b3600083a707320bf46fb8dc3059a0c2c0a289c2966700041d383a106721dd411781630a862cca166c0011bee376c1668e2e966700041d3839905fa1f245a68b7d16a22db459187771c5d1bb66c68d77004246fc265872519d90eb628483ab8c1a4dca19ed2a5067a082a165ce0f12b100866768d77004235cc23691bf1ad500866bb86e708fa363400083ab075a0e641d38da7045e37543768d5f1ac635446ac8d731b0611cc6b386b724ca008492c82fb1a9a35ec6a2826d059609245994d5180020e9c1cc877305fa1b9c1178da7074235646b982cd08da36246b5921b067235441858b469bab35dc373847d000208bc5b28da7800237546d38dd69bab000410e821b1ba937664618db1868e54c26d3c21d043237726d2cc65172a1c846284d899b1200046ac8d6307420e9c6af833b042e50ea6bbcd771b1a1c0c3e487cb1c250b461a78f28859f00041688dd71bb2) (q (ReplayFast.packedGroup 6 0x32723e6c7cd21c55b4e9008c5eada3377c55256cf9bbe34aab66d0291bbd24b68178b1d221e308a215c42b12595b2e08296c9819259022d6c6a90b595b1e354966aad8b4ba441690fe804b0f3c0124c278c5e522a1c0c3df184d09ee1c0827aad871e547d143a7a53e0e9aab9cc5d228a2a7a93cc34f24f1480eab987d49f8307bc7e04d6988061f240bb83cb169e20546b4805724061de2b60d3bd0416011c93856bfa53a0ebab37c09523b94c9e3a5968a804b18747578415004a01461fd94cf00a24462420d327108112ce3a584f709653cc63908f309c5718c427b8497221e02543a58e2aa90b52148884d818b923e9a5bac64507ea0f2c40c8d8116ea59bab5ec81529ed5aee1bd833ea0570f8c1da902b1bbd5ade30396b6ad7313dc3a58940ad6f4dfc84c8862ad6b0f84af296a086270fbc3e38173205e259c18988acad67078c9929348ad6320643c056af8866503a935c61f1bca10ec93556a78dbe5a9ab56c08d28155aae2898692ad53188488687e4ad4f117c87a9569808a131a25bc4b710a538beab48e2ea2bb18843f487e507261cbc39491f51ce6457490356a58b8210bc27f8492ad470edc0da810b0c72387a970c3fd0f5a201a289c51325c15a860da910ead3f1f2c4028fe3072203f42ff969d8e1a427ab44d2170a1a192c26396890b215a6e1e9807d032d42a627f90a8a2c704a40d441b18c9250640d85067a2c636426e8d0671ba15a663699693ad261bf2b4bc99f21155a563fd85d2ad271aac35492d29baf100c6eb569183264fb41c9839100ee01b48a056798dd601fc313808501a659e2b47c0e125724ea44cf968d823e0592911c6490a1a188c0ba81ab206e2ccca0c83a1244551f6a3e87f6ad1708cc81e530187a64c02b42c649249e06acb428b32ad0f00ec2b9540182365024a05839b07225a1ca00841500ee1794060924ead0f037c069924ea3ff143431196870f1a546c077921123fe1552ab3c6470a1a100ca0c92170362559cb44c5970b664be25a3c6490aa60fd484593d7168e06b2b43c6290a1a1e3407785b30aa15a160369418a913100c3da9488aadf55bc9bf526f8a2a049406c926ea83f044c08e899ea283507c927925303512c8e9278b228a5314a48a090d0acf306541c8924f03522ccc08b967924a5493e04e924ead07503418d924ead03494c8eb540586360fec31181a9206e048c2f7899f127259ea18dc09d28090c26184831aaccb5994940567f8c0e204432d567d8c96470ab3dd0ad241959e62f78938accb0274b324dd587920fd46ea430b87ae18a4185871b005a10b422486b325a559de407840eaceb475c84593d7168e4a02448c233112112c6280915e871312c41c4852aace75324a4387e4a8fb137ca3e567189321a4ab37c61b103219d2b36c6ad2cd752cc37d51d5a5024be48ea5667a7b2204c9ea5665813242b4375506192b6213ca60906120994d36320934cacb342ac00a843b0a9d14de29b87e4aca71e348385423810a508a2b0c5611a8159461c88eaeac6b115c22c868700121112b0ac4450d4d46962c786df234958363ce856aa9431fbc18394a0abf31104ade86b70fc957de1db835522fe2392afac39f072e357aaeac4011abd57362db8fc50cf2571e30d881cab6f0d3c834c1bf20d1568e1168492a9431ef43d08e92a2a30adc1b1915086bb10bca5087732392594438c835d222912de47084b6aae71dcc3eb8719239155b647a852aaac7191430e8676aabb0f5c6af555b918624d2aacc85b109e37eaaa7c3b92859553630e8672a1671864859554b818605b2aa2c34502d954fe320879aaa77230c0f9552d87fa357aa8cc4f30cf1544e1e3914c8a5f14bc2e88532a9ff10041c9839506861fec14b4cd199a253fca81c811101e34faa7fccd129bb537466c54f18ee65892963d51b0f1a4b1aa6ec80b19b5366e1f187c704660ed46cd42ff856e0bfaa50c61f273e41340618963294249aaa6dc5a721ca0eac4b185d711f23e92837c3b920de518aa6cd4d906960d3c62154d993920d1c4f14ce999d2169468b528d8c361fb249cc99f251a0172215c42b1271534e069899ea99f191409481aca9931304ade54bf876a1032a56c119281a058c04c809d21550e1e1c382471bf902ee0ba80bb0bfd522e1ef9108a3870fdc1e586252385517690b83fd2a0636fa760c23b00b93a7e76082171d3d50ee1e98194a0eb0e6c83a5435a61a4f6c1359380a8631ac43868692a84f06eca1347e387261f8c3b852cb805e4b2aa11c6190ce617bc4a3807f26b2434aa00c18f03220e442f181aca7f71d2c3bd53e7881640c488853d18b3e05529e6c3b3227d40f61f6903ca78f18749e553c58c2e172a9dacea31e02086475a479787a21e5a81fc3ed1bbe1d2c81f53b1879e1a029d1cde321b54e168889031203d454e1d991529fc70e7c2f98804927324e478d4fe186a6355a798c069270a356a77bcf311fb612ac7f14927924e3bda215c92d127210aa75dcebb1d993f2610b8fc89f673f847e082191f654e663308e9c9e83181c7a090e4a6f70f347505373a28e17fa89ac40122694d8e1c2840ca6a7181c4088d8ca69b14342d88590a69717ac1d753499b0e4cae0158096a47f42ac85a4b69a13a2da28d0c6250fd93f1e9a4923f0ffd3f162db91a086673f143ed8fc6865b0ccc19683ae8a73) (ReplayFast.packedGroup 6 0x143431191a9013a029cb3d49c98f2a3f94b7c89c89b3302ec0e2976f0076504c0de97711b321934937812f141244a44f789ad244626f2894d1d7024a1924201926f28260f4c412912880771934b3a916f00755dc6407881114162664b3a8a08aedf02ecab7c1c503862622911c3b92add188e3118649244601dc599572184163a5a937c64924de5c8403b806d249e50640d545df8f8a1ddc1a582b10196177ab90c64924de03ac5919419249e4e2a33fc67f1bbd5a160468fea817702eca09962b93c63f7e0dd8afe8177193405d88250176278c0dd81c115fe1934540967522dd02ee4f180bb2c5606ec0e08aff19b619240bb87cb0806445c3bc928123ae52ec02c8581013204942c394190bfe2a044cf86232b3603acb9587951fbd03ae1e780eb031d58ae4f181bb03822bfc01d8a808177278c0e081bb197218c43f7864d0c0a2a0457f916f0076334405d896b12e2256c47c86572b363364ac5937f176502ee318962b2e4100ee32487c9270218a4845941b007602ecb42516f8c9205d440f916f0c520f5c84593d728365a1406c80db01765c0401d94d8aedb53cc5ee57118c5e42629c5d037073a5c445994b61893a2d827c0c2150d5d009e0f5802b004e1c6a7bed3ff271631127bdcf7d1ef63e02a61c12d0f6a5a227ded3bd1f791eee1f887ba9f7b537ca618fbcaecf187c21c854ea253200c8948804aa7b10cc24655119852528e3a58d3a9297252c7834feb8c5e3faa9f7c755291a4fbaa38d09f0fce1884a0852658bf20eba3efc7df0e564592293c7cb0a4d48b632394609f7f124424586ad22791c1634587049f7b537ca3881b09f771b7ca9e4fb5846e01727d9d1b524ca1fb27d8c6070c122aba38bc6212dd61fb438b910c9ee348b42c74ebd88a6013274fc6f908913a6e4c385a7152d14865bd880b16f1085e74f97671d36085c75685211d713a6e75385211d353a7e7b88ebd1d3d3dc67df8fbd0a423eea29fc53f1ee2086ca514f719ee2085c7ba421d9f663ed410d821d1f613f26a888ecc9f6b3f247da576ba5b21632bb4ce5b1d06053c745495390b640bc427895b1232254a437c17910dd27c6303860513e15d9e74f8eb080e70054039805c9827181c3028c12a7170efc1de8a828fb34e2c3ec4ed188e63b4241ec2d3107a248a327c497012a193aa81ccd3102234e2a6ed50329b9535e42594d6aecb0254ad04c499f4a426c6244e298c4238a2831c3cd20c51146286882510461e34a8d86210c8e1cac398854d0aa236d498e858d0a261142bb1c6df0da61242933c4410d6e499ababc7fb2ead5d863c79646aebf14342c6804923755d761f183dd15e95d6ea0c91d6aeb31894aeb4a899512169454c5757a3da36d2baad20723955a76b4e80fc884f53f42139508aea7180c54c5751ae0a2caaba7c6070c122a0aba6c6090c0629eab9cc5910b1a047c92540878876021c26755a98c6256a28d2c11b0c9246948cf457d8afa5ce2ba5c6090c0a2a42a82c91b1246230ca8257498b561ae2ba3ce852e8b3a1c2338e8cae8700b40b25741805a03eab9fc3b729155cf63568448ae77198432e4fdf825e0dd47ef51298f561f2c89482c1284a36d2894c6870d161a241609128ab4318ccad05739a42e4be42635143900e461436e9142a9b34b8c96940598e22016424f412f825e536463c5737845e4b9c24757358d12200cb99d48d100904bea6c9732824f04bc0938014ae67274c1aa8c38ae632fd461786c313795cbe652834f14115cb614a9726ae57310c66c8777198129ce1f18919124629cc4619676ae5313cc32e52c18bca4b02b93c2b706851cb6399872d0d255c961f18d88aa23544478346cd899a1b34268572385c64612a53c001294d5c863fb971f8e96300ab8eceef25263b42b8dc3e32c570fb4b155719ae2a275c1a389ccae2f0ee46365715869e0d5461d54db8196536a962d2b5258a1532b89d42123d9591e21c964688a3114434957118bce0172b87c23904d95c06009851522c936b60908dac9b630ecc6d84083823e5c02039c07301055c3650585a71a455c2e3028d10ae13196c49188c31416364463557078c06181467d495792ce350443c95612a9e1d6c34f8a7312ad50e62dd9438a0df0d1c3bb906eae0b2c5cb81c77715d15c0608a8014adff114c24556fd859643929f1c5bb27c60052b7dc62f09ee3d02b7cc77713e941f61a5907ca5fb27ec8a28c5ea5d70b9497e92d30d164baa07cc011001203e24fec9fd2def169c68c5591ab2227e2b7ac7410ef50c26101907684f70f7c0828309033a217c817879d111a22e413d87feade756d46c04dfd876e37f2b78d4f317a1020e0418014839b0edc1d98a648397072c0e6936eaddf032c0aa56ed8c12181454656eb8e621cac34956e9a31a3d1a6ecc92307663762b73cccf2bce31d2b72cd2b1a6a325aa82c3b920b250b23b6c3350eda541229cc11101a614e2b71d50b2919497e345925ea7eb1adc9fa56e18b8642cab6fc5bf006514c63b98530adb75b6c62f438187c60e02b6ec433099d55de1e99576adb71ddc68b50998c0e197484c937e944f29c45328349144d216642c910e8d5f1a5435794aaadb3295453881ef144d5b5e129825d075d1abe35794b484f71d0413d430987c20d3c082819d10be2174817888d114222e418456d5879a0e9a871c3e307ba))) (q (ReplayFast.packedGroup 6 0xf8c60a427b8c120edc438427989ee13e4655410f84f2137c13b40bb87a250543f4403b89ee32da003cc29000e00ec05d8cd3021e5374087881114122cac40491130c8e2044652972f012a09ea087c80f1012043c59683df101e20246638a0b084a24846358355076614ce6f1840a884b181440786332e1a211a211c3550766102a087cb251406043c49086332226191c6848c9f18c652143ce864e821f2c9450191130c8e5c1c08785a7192602541a7827a821f18cc42340919ab62eda003c0bb0b26109431180070ab200ec6098091021e30443198423095f30bc84c8b8a884718cc32e8923118630bcaa78359054e2d0a087cc1315aa2b7c56e83e30c620ee432e909912462b14461967706b20a9c55a4091937e27044c886311282197448c891b1246256c461895680c70d541d99440800f109400386051821001e087862312660f8431984250176197449188c31b222f9c2128c11000e47fc05d8933021e188c031842507c218cc32e8919205e06840809259006a246c47a88dd2b52250436387c702e6125c45987611836169c048410f884a26f2031c4250b2630c2003c425000e18243028a50800f156405d84250c4624cc1f085931862001c319865d1232246c491902f109e230c0d0894314b1001e1f08633136e25ec30295a90cba496448c891b124640bc42788c303424094af9908f016200d4087801900c6001a048c60501221d0c21184af123e1c6402f92d30e361dcc061853292870edc8128141285910962c9803b0176250cb858db30c0a2c42211c42508464dba4a1c623128624ca2c9cd09134602ec31189330c66181432e89b3123240bc489864717ea51843da874107c218cc302865d123240bc0d080ff11ce05cc24b84e90896164c2cb85990a0e23bc1c1893e936726f44d1c623126618144a1c09524b124ce01d8b11007624cc56d450b87be142a499c6050c4600ec05d893307be2b341da8dc69267188c01d80bb0c5e181432e892311862664487d1c1054e2afa458c2370472127a3bfcc7b26fe2e72311cc03197202ec01d86050c5e188c32e475d942223945714623923240bc8878afe8a3f0facbb24451a19e4caa227c34f089d054e064914e82570f7c4eb8a0c816b356c4728b908077334c05a8811007634e205ac0b5182202d401d8cd3017618bc68786070772522a05ac03b19a602ec05a815308a204ac28f86050c5e218c49188c3185e0ee484c86c3171e2e0c1f195a91b1259dc1fd812d0f3a24cc5c0412b87be04aa228c1530176334c01d84510a3e181431788631232248c47388c30c461d7484c8f2e8ebb2e345fb8747876a51aa28fc9a32e2226fa228c1530176334c01d851f08a11c7e6a189228a3f18143178d9910c60ee41da89191246239c4618623203e2e9a285c72126a51146302862f10c6248c46189d721b626ba0a9c0bb19a600ec05a86052b1649bca09890f2c5204ac0a98451118223e432e865f0c625782228cd9117c61b0c5f44153937e26e44d9906f136904aea09926f0c0a04ac302862f2d72218cb8c892311863644b8b840e816b054c2ac8451016a181431788631246230c2858a5b14ba27541dc83e32b523624b3b83fb025a1e744998a488a17181431788631236256c4278919092e15640b890251bf623940628c2f0f8a5584a3188ef0e3e1d7428589430efd02d6302897b138226fc0b8862f092e1f1c4a095a910c61d0c3a38919123623bc427895b0ec24094ab09463016a1c7c28f88b09e5f1b0c5c14d9987be18146e34a0d881e0d3c5d241538c0a18bc431891911ce188c49188c302a65cc24eaca5b0d86292a0a9c6050c5e218c48c88e70c46248c4618a0d0c0a18bc4ea403b99a600ec0a989a5901e34ea01dc03b1349275e1ef94f2934b334c05d89a518222a441db8609184d26960a98cd30176181431788631236213c326882308a226ec52b8dfb11ca306c4908be688a31814317973f1551054e684967519a602ec0a9880908a230a488983df14062aa4293cc9f17ae0d3c6ab44518ef21eac3d89117080605dc1ea89a523a65bac3f393ef0c421c4c971942505c609b20a9c605017618bc431891b109e59d40a9845114b2356c5c541538c0a02ec31788631232239c31189231186246c427967519a6275c2288153025e149c1db88e52a622f8a293ca4b1b6229220a9c6050c5e218c48e884b12362374427864d02a629646fd8c1a88a302ec66996750c5e18144318923118624644738623141a275a0a9c50d02ee188429391d32a361e3422887190e1a1cc42cc84af1b6a107cb44855501fe030c0a94a0dae7e407c53a49d7937a2756b9f8988921f05dc3269128916322c448749cd9236213cae149cb9bbe336a4d8cf2f095a3f524d2c07900de5d6a311c64928c2537c3a0968489df0f443c587e68257504c324926f139604ac311809d0132351cb3d839100ee4c42095d26f282619244d8808d206e06ac1c8839d024a04ac4cf938b031e506401584ef2e32377c4b5895b26fe558438c826d134e0d1c4d244ef8772488c89c96cd09dd26c64d884b32e3126c691184b309df275c4e689f713621ddc15883d300fa4e2427749cb93aa272c506834707663e324e4c3b5227102ee05d81bd038a266405d81c5037a5dbcbb8864d282600ec9378d99025e0dd440f8fdb1fca27245044fe58c92) (q (ReplayFast.packedGroup 6 0x113c5d24f29909e3ca26eccdd910c5053e0a78a02a29b49fc69d512d95961c84593511192522caa715c3f92299287e65490991751255e9ff8410829f001c3269389143e053c4048e2b0c8e1004aba880313721d343a789569c57053c9c4907c829f053c5924ac5a6fe2caa148c09b013e00520a7c6330376218c0a781bb0c66246481791111246230c148893528c62e92148d389029e06ec3198919205e444463c414f9c56001c50f8ac5123240bc14e902301fe0fe40ba93890c9a44b43e483d724f60adc3d283af029e208c3da922d05225c9a93dc00703762b141f0829d1246230c6c894f3172d44b60dd829d1246230c48d895b0c9a2094889935307c207ccbb64ac5a712334a0a7c629270209ac05d4149876e053c562942d109a05246c1414fa04a0edc562814f2859287e9c48007143e0a745928633101241f4889897524f644b4426527b92ea2aa4847cd5b17ad41f63268a3599a658bc69d4a1fa712518c50f8b2512ea18cc83e8862943f2c9400383f928c64e244ba8633143e1ed491688631232246c05a902f109e570c81180ff05125c9a05ac91b1246213c46180b52b860f846c88943926a28d205ac9231186246c4278919205e181405a89432045287e00383f928c64e244ba864d104638ac48c891b1246213c461948b056e49ec49082a1211e570c1f0841329e60d6450f508fa772423c1a29312a11f356c9dc908f176149ee48d884f12321cf47d5927b068a4c4c5ed8d5b110949ee49188c324f62214522954f147149ee49188c31236213c93d8d5b285a2ec2a45c2a12715518e14e8006a8c34514540507d8c66246483e902f1502244c53a409181222a129dccd5b176e37ec5e6538b86f63e0c8c7c1f906ae463a9c4c2a3000d4dbe2d38c5681b70f24abe80db133d4d4e69f937f17bd2e664728d5b17314c4648c912da05e444464f507d9232246c817884f2222356c5d24e2b837618cc4314be59236213c5a3c8e5166b356c5cb49ef838206ec50e471388aa2f5a003cb3513de001c9b787130c8e2f94a09926f262220246ea817d166a2d1c6298c8920fa33ea59aca03000e1c4c5f281772826154c59a8d39000e1c4c5f2864726de49bc15493111012375431784f71c56350c35f4e2b935a2f1c7a08b94966b0fdc32387cb0796205486b8b350552200c155923100ae0ddc89696429b131c844204be5a712280a4ddc3e527711c4e4dd871313dd2d1e5a38d0a8e271c4c0e0800717ca26ec6c48b47968e2a426c4c71303822f94003941313761934548926f10363624b164cc7812a40f25f2cbe5137627ba5f2c9bb0e2606ec58849bb998e30b46638713000e26ec0e081bb14ae2b643248b47282637549378e2b18562fcc60c907d17c9331e501800726de1c4c9c48cc71a753f0e69e970d1a3e5bec6334cc7a8262d1c1fa93530caa202c6638ca105561d547de8b790e9607bc7e142c9a7ae1f241e4817507e2283443782c8a7131c4c9c2c1bb16494dbe38992c714054d4e2a9808d09654cae19492c783822aa28e3d27f15610ca61948998a20306ec7cbc1c114311fc63f88fa09c57202c61547138e2630a26cec7211a791c4e7cb8e2b1b3a001c40491130e26435c6c4c2ab06ed1c4e32383f710061ec48e385eb22020f2c3e493ef23ca1c4c6c496429c5738ac69d4f979f2e342288dc0ff2c813e5e7158d9d1012001c5018d3b0c8e0fdc40191010f624b1c59282a9223647942c08bd71f2e34e2988d26f23ed3e5e3908f9f0cc2169c8c08f971a363f9455452c7800e36747158d3b0c8e202488087410f3d4abe1548bd6a55b13dcb22479f8c661e7a715ce2b1a1149fe4058d389c57001c93f8e2b164949fe3f78cc70cc21d543a58f98a3a7361c98b854ea3530fb43e3958489df1c64277516f8e3a07c26cecd9d1a1144e63aa881b1f5944a63a584f921f126b64d685a7179143de317906fa136218a7f5c91b12b63f6e593937f15953f56619937f171d3ece5f2914514ad3e3658485ab1331370e6e1849e8dbb1b749c14f718f1e03c4a834f2f9496356c5c14f2994ee356c5d44e659ee2163270fc5051d1138168878a1c9bef2b446ad8a1c9b8f1814318865d1236213c5658d5b142d367627b8dc70c0a36726e3ce89198e001a6e1c715075d36f652b874b15593676317865d123240bc592910f1851366631788629b130ebc16f90d69a87169c68d4a5b9232239c93f8a5a998f02a42a94cab82823672624c1c1189131ee0168fb280e7455c03944b387da12ca60ac6052d712fa60da96b497cf0f9cb514be3837e57da5c8c3d1258d2e360dc938495ab20447cd4ac58c124ab2431c60510c52ad61aa8f2894b713dc7f5414d829a5da22bec57f0af90bce17994a69493166c6e14a0d87e2544a4eac3fb299d27062ac94a0928b167c4a249bf838a5c924dcd5031a6517de1f0975c83fb0fe40fe453d8bee14f24dbc1bd1b79135e31d84d684e30d1c138438f876a0e3a34dc69b1cc926d61f08e1e807f166c01f45778c8215da4d9c3c52cad268e1ee90f6932306ec6fb401f803e4aba0f4c13d03d121ee31c887a918b06dc46247c383661f0a4bdc1b32c79255e1eb957e9283023481e493387be0f8456a476187be0f8c1f08ade8e870f7c1f08ad88c470f7470244df8c0e137a2c9c0952865137e1dc8870800f1984003442587be) (ReplayFast.packedGroup 6 0x255e0e28fd513ae436c5f0481fa3d6024414d844f0e3e07143028d2f0c5a168c32d89231186071440f82a108260d645bd481f838a207c5f583550825207e1ef89d71b222e6a3b1cad113ae2b7a38fc1c50c0a1c7c31685a30cb62464491902f1186584c3b181c5054e207c2f4c07d07a652e4a1d818f063617a406c915723bd207e8e08ac28ec74c34ac58fc28e3f071403e862f0ec61c7c63092111a323e9449188c3054e47045b94763853a0e0238fc1c50ec63642227c29b15620a6c04891eb089e34bc04881c50c0a18b42d1865b1236213c14d8d5b17bd1a5e31681c50b461c7c32d444f8c0a113c697862d0b46255c40f83b70d2e287614e962892af18b42d18957076e2ac24abc1c50cb6248c46183df081e1da61a78ca6889f0714302844f056e34bc31685a30cb6246448d902f109e584c4ab87690f9228bc50e92a514b928be3e482b7038a101c32683b7299a28bc9528da9183d28be14e8ade8ed3181431685a312ae1da440fc29d14b91da6302862d0b46071432d8919205e584c4ab891b056e0f34203864d145e207c3b48dd325491da615b8c330ed22d12517c1c50c0a273631685a30cb6248c46191c092af071432d892311860f7c8e08ab1038a196c48d884f056e0f341db902510e2030c1a282fb03ae2dfa40fc2b7143a2cbc561876986c234da227c1c50c0a113c3b4862d0b46196c48d884f053a2fac8a28a5c8ed307143028c61154a43dc472444f838a18141ef844f0c5a168cb84444f98c23b74552429b812207143028a2f0b4628a449188c307c6207c3b4829b089e53cc0e286050b4628a448c88fd1aaa1e841f19347277218c43e38ac717722e7c28489cd170602846f780ff092e15b495484e71b29113e0488a2f038a18142d18a291246230c1f194f30ed2024440f8a2f038a18142d18a291246230c6aa879d139a104c1ac8b8903fa2ce214dc1c50c0a168c514891b109e35543d0829b089e356c53a444f838a18142278a288537071430285a31452248c46183e329e6071430285a31452248c46191c112ae0f440e286050b4628a448d884f14862cec164902506c20a6c5e44957838a0f8c30285a31452248c4618956945f207c04881c523d62c0c04883e3038a47acb7849cd838a305240fc81f0ed202448f5930d1a4e071430285a31452246c203864d10462aa449082c91a35207e3268091080e07148f58d810b46207c0e286050b4628a449188c307c62734153841308220d6451749cd838a18144e64d81838a2c0c0f98d289607181446088f9253628a24e6c5a3145254ec491483592b6213c15b83cd16e2075c1b082fd05f61dcc0618879204a2a8a3b4c09118c6071431889bf0ec7230447c88628e9324846c04745976624a466c4383939a196a17fc52b070651a2164c8f5109e168c3028509019237e4a0b84a30a55092e3c682fe8397195c48c89670203377c52c4091812234ea06dc5a303764eba048c09123d618c406d8101193e332459e87a1251e04244b68c41106e2ee48328cbe8203036c04891eb020200ec18d86311992168caa78c011bde0a740918bb1133e24a48458cd4820318147cb40dba3d6036c3188605193e349c2d1957d1679036e08081bb012247ac592831b0546036c0e58c290b4618c4aa74101812247ac08082c90c0a327c1f4824b1a4d0b2618d82a301b619340e585a301b60aa42e48fa71036422c9eb82c900da090412d933b29b1072e31895912a9e3082080d1eb0202181464f83e90396092e2d187a11069072e3028b1b2536509a080c2a9054618148f587692116017c08093b91649040631887c716362f3c610929b02e60fbc11996332b9e565c32d93470f3a03fc0808103011e246c3a28749133a21fc62e83bb2abe092c3b181ca8ed318c4302864d0e7a1da42d193b91fd6196a3b4cbcf1a521c843b4429b81861e349af40919a760a6c0488b032ac2168c31686050cb624644b38b3d18ee18b42d186050cb6246c427817714fe23946ad954f18822ec4600905d0be21222581d2c71552181431685a30cb6246c4278d5b054618b4154954f17110a6e8f58d2f23d633248f594dd0c622a7c43189191236259c42796cf1ab6308414d8bce812318148f596191b8e34ac2d189ef0cb637dc48d8b03109e0a740484df78c0a58642d1865b1236213c8f982a91bed47ce302838723e5533e6948a9f08aa2f3a6e3d1eb0c0a371c7cbd4cf1991371e3028ae527723e5c5728605277213dc1548dc695cb47ac6934a15942a2394572557fabce31e2abecf1712e155860e08a80aa9f1814a98c4f70cfd544e0dd8b1caa0f13dc3d0803e972f168c35f8bc92df62e5a525cb3d1bbe292aa6ec1c115413c5e27b8f16a2e7506c8b945c78b8e3e9a8b9d17327ad207e986958b103e3602a67d3b915fd529e48d895b294334b49bf8bd08ac7158c477546394861afc55753b987de2642967d6f7259d2c0e5818c07070e333a4e5c9cb18054e2659e8af2a6a72964550838714314b3e64e942716410e1e1f5899086270f8c93f83b9259e0c4c1c39474a4ff22e4a794c8d87c60f746465279904a444a655c3e124f105261db86090c660f840a4865b10e232ac91251eb800e342284cc34b2ddd053e31790991a71001e0a786490912001a50fc62f10c6287c49183dd069e47aa93dc91b1b31113e49188c31486)))) (q (q (ReplayFast.packedGroup 6 0x19345d78ccd01321c849bf8961092e13dc35f88e1096a277c02f967a8e3f070453e8a391506168c35f444f812247ac38f87490c96113c20194bb25021f2c48580990eba4cecb2f8077143e56b438a929c8ebb192c6ea91f709ee168c316875d125223fa3aecb9717b91d2638f85a323d6024422781c128c51c7e8f580910c96070438f8aa11baa564a38fc09123d6113c27b8605294e18bc32b45e9816a03747ef81bb012247ac1fb95130b461c7c88085e90c5a2b3427b91108e3f0244880838323d6544c0dd8acb09ee168c31681bb222117a640a8780895f43dc6ad40b5816a334a14dc62d0c0a32fc28493e481df0adc077921122e20d845c8414fa0de356a05ac0b501ba02448f5814f089e024414d85a323d619342f48bb90e7a17246e68f9f1b9612ba2f4c09123d6192c0bb83c707ee1f2c485928123ae52ec04c85e9061e56ac8fc871580ae1eca2f4d28101321cf48eb890b0c9605dc1e387cb056e0d7c8ef8129161a47e402b80a92a3e51743448715085643a4482429b8c960fdc8f592812976113c04c94cf26760294b2f414f812202d406e91eb0536053c32685a3102a1d220a7cbd709ee053a14dc0b501ba024414d8815124247ac1e9c64d2de50a6e30291eb05362ee458e95b50c66529c32d429b8c5e218c48d884f12b62f446ad937f154502d606e80b519a602448f5864d0536192cb5e8dd50e7a1e54ada85c91b9a3e7c6e58fa307a612be302862d092e4aa4284964f1a390f4eb6d8d28853702441c1829b05460e0c302862d0b46196c48d895b1fb60e1c27b84ae87070f241fb81750f9620549c093d721160a8c86b943523ca096c4a483af22fa4e6a14dd1eb0c5e529c43140b581ba47ac05a829b07a6181431685a307050a6e048860523d6113c14d862d0b46196c48d884f12b617a4554444f8c96100ca5d91d7250205dc3e583cb169e435c02b894c8537113c93d40b581ba18148f5829b199218b42d1865b1236213c05a875c853703748f5829b0e3e0a8c30293528e3f18142d1862d17ca196a2f4cb9911ca3694a3a429b8c5e0a6c43142099232246c817884f0411037606e82a90bd20244ab081bb29720f3403e818f1bae2bfa2f4c0dd055247ac2f491eb0c9a562c98689db2e561e542e48825201917a60e0860514c229f431685a309ee1c7c32b40dd81ba0aa42f446af84a637c22f4c0910bd2192c201829d054e4c241bc8b5b054e1aba2f4d1eb053a181466485a30bd2509c57f47b3aa16485a3b4c60517e22bbc28fc4f70a3d17a65f6838715d9113e42795728413443c50a40dd853a113c30291eb05520374104862d0b46196c48d891d109623d40ba82b7079a02441fe860500fa17a490889910ed21c6c06193f70ee64b4c12c82fd068a207a3b4c6050bd201f490889910b461da4284862d23d619342e488251c36125c70c42098c0a2ffc03e85e924222bec4ed874681bb0aa422791eb199618142d1862d0cb6246c47a884f12320f3404887cb120e08248ef84c7046e037466082ff15011ae615b83fd06c21ae206ec2b70f1a037418142098122241c30285a30c5a196c48e884b123623d44278919079a0ff48f587b305fe26443c6951b0e621cacaaa92a30d26244c9af90df259a08248ba49138f1a0adc1e68345145e244c1814a2f84c2546a4c8caf9070e2ff2483c2b7079a0ff4326899102ee50944838825248528761c38afc898f075c50e40dd81e20374094924f098d28763e583cd23be08dc1fe82b702ee50940ef81dd23ea04a490b972d098d1ece526838714211da6602838716011ae689294150f66080486f444f853a113a1e9c60521ee0f4a227c0910c0a47ac22786b90552168c3268a1d0ed11ae61548cca889f113c15486b8943f04a48eb444fa3d6113a50ed6752b165cac2e496c2932318143b449138186207e06d8afe8ed32bfc1c38c028e8f0254acb42ff82e21424a668df901920bfa38fc91b109e518235cc6050c5a168c32d891b109e5184621444f855229f461f958d09ee1ae214dc91b109e0a6a1e9ca7d11ca30fa14dd2fd1541055611d8e2a8123113c14d8091038a18148f5871f07a6207c697862d0b46196c48c891d124640bc42588c32c26244c3a383ff0b46071405081a9206e03fc2f191b901861da40aa474795a21d1c57a49138c5a07142d1865b1246230cb148957069e244a4abcba913ae2fe2489c62d038a168c32d891d109621c41da83b917522f8408494e8903f255c40f9715038a1814489862d0b4621c432d85f7123a212c6f780ff09ee53a450f4913838a438c64e840f1172230481788f912262c84244862b10c5255e40f9715038a1814b148d2f0c5a168c438481f876a0ecc5cd43d38c0a207c50e83d3038a01f44ab862d0b46264432d891d1246212c4618a2f2972063c06180d9164603fc1538155203e0d645a94a2f838a407c57a495780fa48441e981c5193a3464967834f0b4e4c3469894b9031e1b0c06180d9117a535c591481f943a5c540e28605103e18b42d1887107720ecc9868c6c903f0714630930d2b1634c455a8d188e3f113c14d8091038a18148f5881f0e3e34bc31685a30cb624648179613165a1d8e0508489063637bc2f185ef024624e4931471f8e3e07143028d2f0c5a168c32d89191236248c817895b1186584c3b1831b12ae18a4845806d24c5) (q (ReplayFast.packedGroup 6 0x382c197487b868e0ac46cd4877856e0c0a431c50327b1211e1a38be6906b4b9c136473187aa1cc435587ec903f127c89347f19c4657c236ac4930daa122a3d9c7411ce11ea64d381ef13351dd605887748ebb33ac7b0434b86961d7447247158e2a09023ccc6e100b21ecc24f40eba3ae0c6c9408123133e03ac927478191f203723b4c4af22e637ba12cd51b0f1a1c3c17e825920851d26310878d25ad0b260488d08833f230c4df40918c9a0244404819f080e2694164874929ee26e23a4d1eb033e349c3028b250cc221ea164c091033e181457287490b4618b440481c5080e19344dc8aa91242346c1648dfa8e93168c3168aa918c619844144685910e460a1c5d031065f0ed43cc419f833e334a14dc84d11fa209a0cfc19f02ee024440483f505361f241e5832f2c5a44ac9c08d7527ae422c35880a50e7606a438783af063a0b92197d2c723d64a6415486051a4e2f5c554862d065d0a6e0cf809123d60a6c40482a9229a0f241fa8177222e1de494091f70db2015c1d3429ba58e47ac154829b0c5a168c3028bd715520cbe6ad82c9909e246c3308658853734a454f8685179d08261d383a310e9067e164820905360e2c7ef82c904120a6c1c58aff0592082414d838b012220249c08d750d620f5c0ba91eb0e921cec387870b199200ec08385a30c661f2c302865908fa246498883db07d640bc87683af1802067c19790728e930824986829a87170244404838387ee1e041c1429b812219344dc93850e9108263d4820912ea2bfc048880923d629fc664803b020e168c31981730c0a1964414847d123231041c58921053508268808091101247ac3b4820916351da604882a90fe213dc08385a30c66181423e837d07d61da41518a588ed3181432c891b109e20243b494cd1ab624845e447f1a3d60aa43198605153e2f3c94d87b9a55a356a104c4f7142e168c31686050cb220a448c891b15ce213c47a892104111ea604891012a061d268f587491a4d1da630286591236213c4148b348e932c9433081070b4618143a4847c85930b2469d474987d61c7e1518c2885930244164874920fa02448f5871f1a4e20249c08d750d621cec385869104d618a494c86050ed219548f5864d0f7249cc74990eb0fe11d2638f930d059347ac048871f253258643a48d270f5234ec592865505911ea630287a913de196448d884f211e2ac23d4c6050ed32c940dd810707de11f23a4cb2523d64a643a491eb01221c7c32a8d27059234ea3aec0c729dd0b26404895110b60fbc3028aa9059225ec68d892118c51d266938b250c0a06ec083847d07d61d1614e8c288e3f45340484713889a31ba361c12f06ea3d7a34bc4f7108d17a608487a120c912be18d94050132351cb3d90ad072601dc4cf81292685113e0e481ef1ed5092e3d495c281bb18b46ee40b5814a422a048c09101ba092cb3a80dd049602d40e2860523d6113c31685a30cb62464491902f1186584c25781c5159a275c56d91c105422afa257d1eb016a0374125844f0c0a18b40e285a30cb6246481796130c0a071432d892311860714487444fa61a18145e88b1d05ff0ed427b8876849702d40e280910c0a47ac12582ff0c96113c31685a30cb6246c491895b11864dfc0e289d70c961224617444f838a1224696850b18450bfe0e2860505fe18b42d1865b1232246c817895b2c262b1217fc1c50c5e5adc696424b849602d404891eb2c4e0bfc3258bd1089e12245c4444f8c0a0714316865b1246230c86d8bdc85ff07143028bd10c5a196c48c902f2c262b32125c0dd016a071420391eb0c9a562c095d5b50b9220947d340dd8256037405a91eb15420714302862d0b46196c49188c31486275c52c91c1054228b2095c0b501ba0bfc8f5844f0fe6246c4278923118604ac0e2910301860edca358dfb0c0a23946ad824b238207146ad82a11675092e7978b81170e0f448e0878d16620d849af412b838a440c0618dfb1ab60edc30283df081e04ac5a38bc9068a092a227c1c5095e2f4217fc0dd016a47ac17f85a328c602d406e91eb05fe071430285a30c5a196c48d884f1ab607143898bdc85ff0714a674209942e0bfc58a40dda3d6024405a80dd038a082422786050b4618b432d89231186246c47a884f123217a434b8aa9076e0bfc881946b01860a741ea8c1917e61e3415b84c706051a5e30285a3038a18b432d891b109e0a747d945e9841218142d181c50c5a196c48c902f2c262c92227c661155218140e2862d2e7d082627b8605089e07141048aa0889f0a7461140dda3d6024405a80dd0c0a18b40e285a30cb624648179613089e2cac203864d104a445c3a08a5a889f101c326882501ba181431681c50b46196c48c902f2c26248c461891b109e1f2c3618b2502ee100c88b87790db2113c2f482352daa181431681c50b46196c48d884f1552239463145e9a91a3ecc5f98239079a477a227c6050d2d08261db8c2681bb0a7406e84070c9a20943bc91170db2100c0bb87cb0c0a4bc4a4691d70f7e1a245508331250e5b4a06ec1c51b320a7422781c51246230c361891b0c0a03743b491c1106a0822227c1c5163e052455140dd838a2b5c0a48a54816b024406e80b5038217a4227871f2cea29fa38fc091016a17a48f580dd089e1c7c3a484f70b4618b43a247498c96100ca5d92810c0a) (ReplayFast.packedGroup 6 0x5dc6d1849b09321434bb08db52ace5d7c6db80f124d5145650a85151a753c4e312873516a525d60e1960a8a2b14549868aa9080e19340e188230ce230546844515880e145483e89751a7533461da94e2943f327c59e8a9e92eb4f745548ac527ba101c3268823124207c41ef81c312ea2e943a589c1268e2f442cc8c6e92eb070c8154515880e41f44ba85150592281a28ac51527b62ab228ac3df080e19345038da90a2925d6203864d143e208c4908aa927b649bc4ba82c913f656d42e489d30f7a1e848074a1f838640ac5eb49ed838605f41ef82c92c96287c4f64a15880e19346688a1503863c4c0608aa89ebf2a3c64f8a9f2a0e2a5a789ca15038a281c203864d10421d543a58f129e93292cb684a15880e19344108a151a75165e3178c488a2b453c0648d1e836306c4a0c85970a2a493a165c2cb26fd030682a93a900ee01b40604c6f98de039408d81649e0b20247824f2f876a25e2782d4f520f907c63049752816702cc0f84eed8b363b4a76fc64d13d217347d34a478f422cf499488269117291c59e8a3686330c6444549af876a26ba769c609257d382e08b92708e2b1f2c0bb90ef0e2a0eba49ec3e112791f0604286eb0d02034c1c993711c150b1e0bb87cb0806445c3bc92810f82475a128c6150f8a0eec034825126fe25644b188ad10760b1a26ac2b107ca557c26a4ed187d64cd2767d3ed01c6298275cc61f2cb13a9e26180d71bc90946390806904a24dfa738c3c92b0524a61f089289c47464c5a74e19a3ca1a1c8444e11856207bc8e6810b2a01382e00a809b00e924f60dc893c9bfb25ac6ef4df9899e438421c96709bbb37747534ddb9dce3c0c2338ed89b9b376c6e64df7872649da6f8c00d001204ea6f6c0a925011f0602b87c09bbb3c1410c8eb884373b14780821b1d69376e6ed8ed11ddd376e23784751da93756116837a9ba7010486c90c688db3bbc776846d1dbd37367698eec9b9700b42224dc780160024a544dad801651ea6cdc2a70e79365605691ab1d2d364645b86af2e45360605b914a9adf4ef405647f98bd24ca43fc4d69814a4a022f5c5eb0be6376c7f14d55861e463241ad5bd106922c645885fe9a8f05ac1788164862f0ac418b4ccd823a3332675c113209d33360899360998f118c6764c6fa8164ae492740c1a4a617942f181ad03560e6c04e924f25ea03022f4c6370bd123ae3a588ea958b503408c831b06c62b12563c3bb04662b1a494c1b5125131b6b0f808b2156511a162c85b058a557a06bc2bd01ae4d0a630c1b527f530ce31a838e964737945914c2787da4f4a602c7b706852fe62e0816c97e7552c0c44beba7821fa439482df075e47ec1208553248a49c25f3c0ab09152f9676381451cf52ea68d4896a9737503c024848a97333794269914b02992e5ea2895fd240d2e466b49280971318ecb454b2187f6458a3c1c5b50a1a093432391cb2eaa1eac3c18b20847b13fc2e091c883fb18940fe836115f608f4b034b878f3a58e20c0c3dd076a102c0c088ba8f131e248ae87290e5e1e0c9038e72970718ec3a587c712ce221c8ec88ac830305c40c04b818f1a53f249bc6250f1a03c421d89368303031c158818096a70f447674b4f9ada4e442694b4789fe02b22e9c3d10ba6427ca2490de968b18941b182b7047a581c96b8afb03f908f61e884010f1608f259dc79d1b591e268f3915d2d521e243a78e72966b1ca41204b31a5e24b82591c4cf09a210ec24d80148a63189439490210fca107c2984b21a9fa5ce2289cb210e521cbcbaa8db50f0a144a590c6252c0e479cbac878b0e9e472a580c0c3214509363c49646848b0db40b14181912a213c0c2818105a60b5c2ea8249048a093211ec7851602481c86f823d040a5052586c0ff160718f40d04b018c4a5a5411e91f495f71ca439791f495eb1cbcbac4aef8466275c45f952495db167cb2d49758c5212bc18d809312e92b9631e93e6804f0f5c3149095004d2b7e07f863d136923ae3fc88eb0cf92b5e8d2940a95a306d47f0431991420c62563c74b1c212b1604c8ac392fa058a4a0c36729590e2e1c5910e82730d8c09c407da0925034315894080e701f49278b23022e01ca55ac0df03212986a0f8162924b0f8c4924a5ba0925034315808d280d28be4118974943f184c6fe4a158eaa4582494c3b7125115be28385990add27be118953524ad277e4128764934b4794403499b81563a723b2c64b080645a209cc86b056e415407083cf0eca04e236ec3fd21be4b3436e8806921f06d44874991811a37b40b2497d81aa039400a497b8c5241549be8975a7024e846ba49518b6a49524a6c3010fb622da398d4b30e621bf22b2c7a113a513c62b284f09293186c40c867691231d2c04a8890906318fc41848aba96e4dfa43fc63527d121b604580ac90631d2c663477d900a200c97886d9291a1efc2ba94208d4b0f446af467d8c6a125c27a88aa871f05c499c85090cf90e0e40a8382871b25f43d08984865f0e3445c819587be065215ac7770ef9074e1e28d6e832b0d3420540d985623d22049c3cf237203644cf819480cf1f140b989070e4208cc1dc83df10b640bc430887f12b620bc45c838f2a46549486882b5065e024c04780670d4a20c41a6886d03a524a6a99835322fd244e7078d5a921f356c426902f2d41241e1ef83470562))) (q (ReplayFast.packedGroup 6 0xf44a5d8177061e1b843b595aa824b59d494080990806192ca5d8514821f4a0404c84030c9652ec8eb87cb02ee47ac092956b1bca06c41e3810f0c3e368c28680f108761ea42aa82e30061043e8f5864b2386100c15583c7021e4c2493791d7250205dc56188091a362ddc88b8779083a169c02b856f0b020b9cadc4ac3955218bc5614b6f838228845ee4ac39a36312469c41b1821e47ac937864d158606c44128b64958719342be959b2e9a29fc0e08ac288ef56e4511847716a90d36326834d23d51cb63268403079a0e9c41282c920e21cd40bb83791b210d361a688250e592d9632584030f9605dc88b877916ca5b8a2bec8090afa26e2561cbb30c5e196c48d884f144233022cbca7f19aa165c65f46d98b3253ec4f4456fa966482a1d3c40302ee445c3bc948d0db208e41d343118b46278a086c0c50622334c69d8ac301fe0fd43aa8ac505565b04154836b078e10744048d650c9a18c41f687bd10362dbc5f587f512da20dc413810d19261d2c7e581ef16d50436074878d0c42546c18093a7021a4d242b7855497d71e8464f4b6f8f7a1d5470096e51f9632640f78b6e95870dac9388099013a2b0a580cb01147d2e6666585a1195d2856abf94bc89af2cf463b403f8c1205c4284859b007e135c2b549f189f2168432b49d18b362a623bfc9191236259c4ad8b3d0aa71dfc6384311818a0c4450a855313a245322a9c9f1131227c455882c9142a27c41fa82ab078e1934782862505521d2c6ef896f111a290c7bb808d0aa649c481b85ef17d60adc1af831b02464b5c20e87490fb617245cc4beb8e96377c4b7888d14862fac1558a2a9eef0fb48c14f0587ea0f1c326881b0eaa10741af874b1bbe25bc4468f050f7a2a8480d8f6b8f4229d2782c74b05520fb42a9808d230629025f5c9bb14e92c06b6c958693ff0f0c52149f1942a238c1648a0b11c60b249378bb90c9a27c484585c92b6a1d544ff874b01563fea4f8d26f0c5e238c5dc89f12b6a27fc33f4a15942a278a570c3d11e09285616493b115010c460628311229a0f444e88f050592278a4e8c3d10f9220240bb83f505521074501835f059218945f5431186222744501455b892e156a4e8c2c90382182469d83ed0e964d1c2d385a30b56346c6938b8119d90c4606283108ab7505c274c55b09d10c4650a89e314161d2c6ef897312de223418847a98bf65392188c3ed0f8e0fd415583c702e2193440d8755055210741af96c11f9a1ea41e08233230622d404685530f7a406c18889d09513256c42783c50dde53043eb805f01861c645704a15859207043048a1515120fb43a5934721f233642cc85ab2b3613cc1ae8cae9513336c50ac1c10c9a28543a59138942b0aac0e0864d078e0fd440d841d06be5b045bd8f77194527de404867117ad261e2d1859b13ed01ce98090cd2aee034c2f380728977030c0b240c5818a318a0d8c7cb0c9205dc0d8951b0976368a4a6d2f100b252ba2bec3d129e903160628c2883630f4432584030f9605dc3c6951b097e368c4a694fd142a1ca424d80f10afa36d40d8494d8c4a261a396c779222e1b6432584030f9605dc5b287ab0e5a4fbc15386890472475c6f690630b1616047df844725791cc627f923a8a2b03ac99d864b080652ec8eb830f25aa4a041e78bb92b3e1c549ae41538c0e0372062c3df0a2a100c32580c52cea054c37893692502475ca5d9309013204444be92530eca18bc4048b0126c20a9c0ee95bb129a510c3988781ae9619844ba8aa88e63189421d84330e6207c43c08a2d151256e23c0c1c3076e1e02580c62f07be2aa42038b010b3227360b6836d0559054e10480c502a659d41e883df080e3c14838878d054e07c41a695b50c5e2c044c48aa1145a07144e64b0183863b4a1a6d0710f1a0a9c4d08403021e0de41a649a18e6a59d48eb8ded1b024af21a6c0810e6a41c40bb8d9082a708240629675080e578c1e88f0502a62aa41ef81c30c124a6cac78d2682a7101c06283d11e0a59d432587cb02ee2aa41a6815314050d361ef834c930f1e34a8d850d098a428a1a6c6251a361e34a8d850d229e131458040c5880e19344ef80c504130b2450140c5818a0f3420187cb080e05dc32688251372445c3bc86d90412445c42a864b08061f2c2038177021e2d9498482a706f20d344c38a75145a0d3c7e0434d880e0de44e989a1069a3f024c3c3df1a3656dc64f40c5880e193441291170ef203148f5898701d65b8a062d3b11552101c32689b9276234e41ef860703864ffc062862f1b6f13cc8844b659b4612649f74987930e0b244f6c8111409261e16489ed130d2d7e27f835c82a70f7c0a94a0989fe02749278de52db9235ea6a8b648f03441ca6a8b5e818b03143c0862f27620f7c9ff8aaf13122a8430381c511ad1e0606283df24de4ffc55789890c0e071431791070b32169c50a8a98818b0f7c0e180c50c5e1e04ada8ed28f0336dc0e186090b32589c4f489d706ba23046968781141103167b5810f0c5e0312087c40329be48b4a4487b5025a5c9c1b08294818b0edc0e1860907be36dc4d6823313ae453c88488b9110e043c06289b313eb169c50440c593ae22ec42795f300c2019445c8233076e05c41ef8d2113ea324c3e291e31b1a0314456869f0ebe45ba7b5ca150b3218bc6dbc1c307be3b4a50ac64b0f96) (q (ReplayFast.packedGroup 6 0x1f3c9df83f7238e244c5ec880b17b51486250800727ba2aa44898bd6816709143ba80b30a4206dc1b589f70f9e2a424fbd2510e3b06dc554452181661dd41228c290e4e342415489f70a42202c9fd8bd88a4320249df83f7078e0aa415585211cea0fac04a910f10be22345ed871d194527de40493bf07ee0aac1e38e7513ee4fec1f58ca7012a443c42f8b7b111a1c72393c24501661dd461487271b6634ea393c36b21ae1f3c53087269443346c4d6c5a519d91c9eae2836b15521d1c2cc83eb0c661c9c69c47cf81c24ea403680770106058a059c775048a02cc0db81bb23d6238c4c4475f8c66443c27c87ce81670914059877483a7074c42d47318c661cc455496cb193d1cc65578ca520d6216c42782a916dd02ce61480b323d6238c398875f14051ece6a18a028ebf20243af892122991d7e8a68aa913ee346c7078a208e6320248f588e30c660fdc9d58a0327de1264385910f10b640bc427891915521d7c3d98d1b0b561cc467647b38c121d7c32c8d1b09e643843b5c05f0102588c5eb475f94424aba059d1eb11c602cc3af87b30b32181c8f58db3221e2ab442d970d0a1a1daa3d9c6070e8d1d7e8f588e3012a1d7c69c91eb0f662e046d9960e8f6736ccb86475f8c660fac0d1886112e250cc3048ddf155902ce8f588e305521d7c8f58647238602cc30f850d012a181c1f58633034650cc42d859903a62aa23afd1eb0c8e470c69c40b387d657143d980b3135a164a059d5c5012a0f0c11987c507d618cc0b983c7034650cc42d885f109e20bc44682af1d3634dca60875f2c460d7c0598c908f6757141f580950f6650ca561c74b165129861fb93bf0b6a03a40f04a0d91c62862500c6050a3d27e68528e6492a733ec2d28ce08ebf0f144a9471d84664e3234fc0e90b6a516213bcde313ad02ce4ad904d28ea1a7c3e2801907d605cc1198061105e1c7413b875f016527d630386091435277630486031425204657e8811164d059e0b39022934313dc54748d587be104486d83b71555227e30386031a391ece4fa8d1c8c9f179c7da432f8c0e180c58c4245985203141228d270c9a26e4404892120fa191c8898b2507d6334c68d8c9f113e2aa43d98d09076e20240de907d0cc20254487864f17ae1e74153832f16ed1ece66981bd0c9a26e41e8907d1012189433890fd0e522f5c05d87b30ef5227e0de863307a24f748f58a03113e169c082834f018635ca122c0c5048a26840de8b1d1342070c0de864d11aa20944ee8a1891ab26840e181bd11aa28624d0cccb13422bfc0db864d104a2a044eec64d079e2ee434091eb01c24ea4b47807700da16ec221808319da058c1b687030a0a249a4d0c8d512772bfc0db8a8090d30b244ee42458eea0314614824519a62aa4432c3b707d64c848874775818a2c92285c4f9160d091612288692762279c4d042458eea091449d8ccb10ca49446948bcf0a163402432cbb92b6a0fac319886492774f74664893b13430b244fc493ba7ba0fac31987592b6a219668a8603220e0ed45e842458c6624ec122886501c221ac9d492512d1e565403b806d0b32020c32d816312460d14b184865848a0fac31991eb0eb22192122c24512760fac8f587591986566c2c9493ba7ba334c8ff83eb0c6621966b188b9123253cc4d68865178d1dd658e88d50eea21a64f388688eeb1dd4122c0e1275201dc0368083048a0ab23bacbb92b4a2bf43ba88c111f218bc432967f1a3923569ee8869a76247aa3bac3df29e62b323b5c61f03a51cb638191948e4f05b4061911b02d51c562cd85a518151c260708a6127511c1e1dc86070b3624fa36ec6a103451ae627c865c8d4300d43ba81848b2f08fca0a457d87ee20549df45158c6640bc4b3947c89d34ec450041d78c0e363a0e7c7d103ae085412184a12ca61cd42e48f9f1ede1a840e7886912761c9c38387092eb21ae47d086db026a1fec78e8f90898f25b43d08837007d03160628c2888ef192c201928109fe2824219848d0d520aaca5a43a79bda0aaca95434d8d1e54ba0f0c41b02d903160628c62828325ac4b79417107213a2087d295242d043673e8ecd028239b2062c0c502ee04343e584030c96043c56294092502475ca5d93090132494c4be8cd3078e0dac155816d1ad237b41548057075e04940f04241860256ec2a095ec83c32ddc0f083012b763a5c35b94b483c319340f0802f05c652d424685c52cba1984b8e8cec824b5a9c941921680af4a04325840323f2015c8139216821f0434062810f055204920d8c64b080623542b79216824b278c0878125079a475c32584030f9605dc326958d074e2094164967520e218943c5878d224e0a9ca5a85c9093226840d882b7098e47d48a184768363043c09283cd074e0b24326882520e21e3404082a713421cb2092c2a90699043e50192810132475c32584030f9605dc08782c9024a0f1c15591c303620adc1af8a0d02521ea4a8f86dd048237b48fd86891ad2438448241b1a5020264201864b2976475c18787151bae4b548c44125821e049416492810132475c32584030f9605dc32685150afa165c1e881b12a362cd475045978592475c940864d104a29fc88b8b65038238640918a091dbd1456087812505924a0404c91d70c96100c3e581770c9a15f42cb83d10c4a06c415b8b3102461ea4a5741b18c4a) (ReplayFast.packedGroup 6 0x334a189c313105f0bdc5924313955257144178d39107e0a8c0598cd307c249fc69d89670626350459d8c9e905f20bc41fcd1b0b36349a417c0b322a20a8c69c8c9f0c660f9c6698d1b136653ca40ac5f7082120464e88aa08fe31fc45e8480b8c0e182452247f18b362f223e7c2fd000205523ddc77326311ece08589b48f4b5764aed859b286e324a3accd8727ea0c023a4c94b1d99055615b937102aa25f236cce2901d2546c3c68163060237c49d3415582f60552355d18903ce4fca17bc90b054619344118e9482d30bdc91a40db8b7605a2059c2c301660a7406d45d1930e27f22e6c3e129e6290a2e4c60915010df6427862f226d0d7e8188934860b29b41718b9c81b7082416180b30c9a036c18282a313710c1606d88090ba20b0c059864d07a2248487e86250a461ca405d835f060a280c83e8b250a261d3c2e48e73026a3d840828107192d0d7e40489210f650aee1e093952c45036e06d8e94840b1b5424986fd0d561aa48e441fd8c12500c0c1406b907e01aa06dc5d1058602cc326835f0eb20aec1fc82b70546208c41283d12a361e3425f851303fa1d24317872915f62e5c1a2878721e61a4c2f685ef040a1b64b9380ff1b7e079c18180c322ea012437287030ba6017c2e680db0c120df453f8f231e5e26d21beca7d1aee261206dc65b244a246c48e837d07c2213c425818514fa036c4bf45cd8b9a182450b45cd8cb6246c491884f1186060c2098a1085770d7c16180b30eba174432683051046209420083d12a361e3425f85130e522e5c09a851105420de43a483a305761a4c3d285cd122e005404f94ca8f4b1d7427f87a5013e029449b80148f4b13fc14b80ad040e37923aec23b0136126c038805c8ba713fc88a435f8ba60b0c059835f2b69174e3ae864d0ba51dae200920705064a7a3aec2c301660d7e326835f0a260a8c41245238d0e1a2457a44fdabe21fc429184fc8e7342f414b4731a5ce57a22b2c5590f7a159437bc64d0b9256d480745658aca282a01fc79d007d17462e882c301660a8c37b47279f924adc75d42e3878218240c240f18bc617b41ff817701e23dc42aa80310e720b8c3d245d18ba23a5237bc64d140626e457082c88c531bdc37c86928ba30b0c05980a125020d7a2c9c73b2cc617fa1afc2c301661934a4e430585860a8c059425b8092049210fc0c5043e02ca0c7d33b031d087e50182c9043e07040dd8a0c843f07140dd864d09d2024457b40b38166280a099c6070c12262a059c133101202cc1e387bb043d09661e387ba843f001c61480c5016604cc10f914d0ab204d459283eb108a216c08385a304b22ee41fb87cb0592213c1f5817310120f1c3268aa90c1211f4279830504b636e46dd82a90c12187c4278bd704660f040c2882f01860abc93687a9075e10e4268870f0e71096e12d85cc860b18243b5425b885e187c88a91330bde1df212cc2c907d6346c4718730843f03140038559026a04cc59281071012168c326875c8267001c0598c29018a168c1e38559164a0fac08383870ba221243ce825907e20adc1af8593133a2d2c6df8047026605e417d80012dae087c8c44259964a0e1c304860704b2096c490881517720fac422886112e20e1c3048559143e2ac212dcbb9155d09661c386031a35073e40a89208167001c31685591852031405981cf04b218a44f083df140a4a6c48442598c9a26e412d8259060a0e1c0a4860715550c164fa80dd1246230c46a425b84b25d3c50e41cf940602cc00385591852031432685a304b20b24b29867120e23c4c0e788090ee6096c1f58387108a1824301974d205e289445c91c084b7277406e891b1246213c47a88c304b647045078dfb1571096e50894c715f1096642a82c88167001c61480c50166096c12c862913c20f7c9ff8411117240bc887899684b3096c32689b904b2181c30489f52e9e29141f595e52c2509661c3825884b70c1412d862993da278212dc25b07d627843148bb913e5019e03391cc8c5318b4301859b220e075c4d7430584b619345dc89b907d62114817891911720e1c52486071986275c5e5425b932e204412c8bb9065d096606e892311862b3c57e40b384b2001c2ac864d20fa208c0594259818a096c1e880070ab230a43ba8305056e0ff4156836104b2156432695b50ba717247454595a23a0532182c3eb0ab204d42ca89211012165c18296270622274ca9c94f2860b0fac3168305034248948178609117225e44eb897e8b2f041c73745958ab204d432695b50b923d8408383058216274a12cc6212a361e34182859505fa087cae5833b20a25a5457d8d9704b23a8212dc3d1000e03140ba8629164a165c4048d7527021e2c3c2872707fa3a8412d870f0e3639cc17885d28e4f1564326880912421724ada81351ec2042c64f4597818a001c2ac8c29164a0fac0ba83d1055a2ee4ada87271d420d842cb95cb24ae03fc3ce88c72449165e1b082b707a2087c0ff820105fa0bec2cb933a8e4f15645dc95b507d64ec416497070c5a196c91289230216230c4e78935134d164e06183eb0c5a15641c381070ba235cc42483450f3a4b34b0890de800f001c69345218c121d1a1e9c3eb2536164a059c92107a5001e12280c50166148459281b70942001c1b587cf1551148612280b30942001c1b58c290eea1c9c40482a90a42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182033c2c300ce023e151821e81130224287406780c24f7438e406585860a8c003406180ca0b0c030877480cb01940338fb1011d019e033886b0165023e1618061000e023c09c80651852019c2ac80db04964e8c2cc81d71501092e66c8be9155d075e5cc845516be32e206dc2c300c2001c04785a100ca30a41f580b300ce03a428c862d027a036c5dd87732456147c5df408f8166019c435808e827301940308c2907d602cc03380e908ba0dac7d881d681b72f7452183c501b64132047c0651f621482032c2c300c230a41f58067000e02cc3c6951b01121c642a9886b011e01942d08bd70272275c57788b9038e40bca2d91cd068a29d46408d4b289e322209cc0b3011215645cc8c79289e092c8e6408f8166019c43585532a361c643c683d100c230a41f5817301d217543048a81148608cc4eb83b515de22e445681c72921019616180b300ce21ac2a9808900c230a41f58519000e18b409e94330cb6489404789191236248c085902f109e230c09c89d714da0c14b11806510f104e6059806710d6022409c8a368aa70b0c059806701120184062836b0a1f0aac36c4067858601840628b250a1e1a841618061000e156461480b30ed615f42a988110fe2166ca7680e10dd626146908cfb00ce324a2a9c76b0586018461483eb0a1e1a84003862d0166196c912891b1246042c4ad88c30aa62a6455787071501154e07086eb130a154c4eb8ba48ed71a841618061000e1564059836b0ed61664b0088108ed702cc28785210afb50a4ae2450f85860184062850f0d4202cc9ee8a188a1f1a840308c29016615f49ee850f0c065d3413b8a3c8a1f0b0c03080070ab21a8405993dd1022143a3a3c9d7117e33422bec0610d4202cc9ee857d03e20b0c0038c2907d61d1c1f882b70ab22044059836b0c5a031432d8919205e4c4c70247478ab220440f89225021629d2350c2c300c203143508b248dbb17f43d446a18586018400381390d3f166c68d452180c2143e3a38c2886bb0dac0b1413980c21484614406180c220ba06dc95912c640bc41d890880c302cc06d886b027202247d880db016604e41b180e900c221ac15083e101120d7428794f31176256c4a58599155e53c498c450f81b60b0c059886b0542018409c808906c60d749ff86330a3204f4304850f0cb6166469c87bb10ad143e9ff891b109e143a1aeca4310164ffc1f08633058602cc0748519027a0d7432d859926321dcc5ee87d50f761b744ac435d90164ffc1f086331232246c817884f2046068c3508bdc827301841f0869f058602cc06d886b0a3204f41ae93ff027253cc45c88bb205e213c2878c9f239a2a7a287c8571a7104e603082c30166036c435835d27fe0f8434f82a10c66146409e880b17ba1dac09c9023034616643dd86a114850d7603083e10d3e0a8405980db10d60a8c31980e90c9a1f2431083d10f1a2484a8d882306ba166409c94f3118223e432d82f78c122aa209cc63305ee04e432d435d8802025c2a88d870d6617b42fc850f2b660c0c90388072a161db439d90750eba245c04f92d485ef2464817884880c31a7c05980db10d60a8c319806101125d3c17b865d0cb633642cc8b99150213cc1ae803a85ef036c05982a310d60a84030808906c62eccba7891b12b63364b12877326fe29fc5448cb680c31a7c05980db10d60a8c3198bb31502182403087a50cba196c66c84f30b322e6422a835d1971018605982a301b61a7c5d9886b0c66018432e865b1732513c01d4061923240bc0308a6d239a29f2030c91b109e246481786330a320b0c059813d0782061c0c2806500c20bdc43cc1a3034200d4058946c8d3f0a8416180b301b621ac28c813d0b6a38a434f88d527fe261c69c87bb1552215e30383e10c6649fc36ec6dd1b051eee05980e9109e215c45d89652ba621e41a287ba930f4ffc1f086330a32202c3b5902303462f745208ba316721a8483689a291ab0b0c05980db10d60a8c714974f0a1a16d431980e90a3204f45d98cd9078623544ac8963205e20ec63b8a7f07ce24260d086dda05e1b7246ad62526fe1dcc90c8cb68f4b24648178c77239a33223b5d2bb17b90bde1f38c768273182452140db8166036c4c289090ed6101c09c82f70f4a0a84ace47a58166038437588bb12b63f6c587476b82720bdc46a41d782da058c2cc95d0827302cc06d83cf02ea19343d2840103ae16644c384071212209482a968f0272178c40193e1252a1daa4c3c1d70b32036c05982a312f35a3ca76484990922e923d2c0db05ee02cc0eb89790f4a26161b187088f4b1e943de96e51d2525e60eb859901665a3c06d41d78166036c0eb82a319a650a44a541d792120a8c0eb8bb29227181c3018bca83af075c5ee490981664f7406dc0db17ad21268e68bd081b70bdc06d8b248a2b053c64440db81b62aa2189c6330c1229cc32e83e10a29036e68d884912260c4c1e887c9016624242cd89ad1a76349c4bc8c9f06c604840aa80da92f318241f083b50c6629cc32e851525d9244e4898aa892970ed449f491d85462a02489cd1b1092182418986331212166c69385131a12356c427891b2e7524261e08609127d0c4e1898bd691ab0a8c57f431385ee0c4c59248c789fe5aba189c8c70626571446a86330cb6556c49148d585463362463c3132b8a0f0c49f88498546) (q (ReplayFast.packedGroup 6 0x1ddc87283ab12be175c47b8f410a5e13cc20f84cf24be47ec70c82c10832445a0f7c2a3018a1d942cd80cd0a120eac47f41ed82662aa40f681ee84fb5bf469641ef83ae05c415181ef04f90bd608c816a84fb347c13e816f178d09f668f8d6505ea03120f7c1d7054603146b280cd062241241b281190bc607bc17583ed0c5e09f42848e010fee25ac4ad90e51a5109f613e8dde83df35940f74311819a18bc0b881ef07da0c442cd8e010fee25ac4ad90e5193646a45e943118c5e05c41888c97179e2ea4b674311819a14241d580db194107be0f7859b1a5507be69e83ad1a5507b66b281d702e20a8c062864d03da07bc69182f5978e32445638d1483df18bc0b88d3b07da07bc70087f712d60a4e64b91a9179d09f6066896b12e2213c47a941711f24cdc29584950cae017c20f84f3099907be06d8c9e83af0a8c0628d6507ea075c325928123ae2e44a5d809924a630640f78599118e1c520f7cc21019a09f20ebc2a3183607bc15180c5019a359461681d706ca046414982eb8b3205aa149cc21018a09f628483ab185d075e317827d0b3630745f88e0103ae439213ecc21019a142406d83ab17ed07be1518d650c9a07b460d8c310c5e308c06d8bf483db0aac31282a31aca0fd4824940d06ca04642f780a9014a1bcc0b584cd057a17142199682839f07240f78fae81e303c46fe416f8466296a09cd2f1052504ce55481018386334a06dc4c7167900fe3178171018a036ca06941302320fec0468c0319ae1f1c1f6874b0fee25ac4b6896f106e22345d882332abe09f41578cc9197e07b401f834281b718bc0628c0101b6502c0468cd70e9640f41198bb281b7335c600817101b625ac5d891a918ed03c65d691a918e5036e26b96ce818329fc0629629155a04044b988c3076610341a38c9e811318bc04480c11232195c8828cac8183259c47e808f02de31d2047cb3d199102260308c4716ba31f46588bb7056203341dd81c9069220f4882406794fe2464491896711860f1c1da806707c610341758a2680cf28c453b8a6b07ba36aa030c0670c12180c302808901824ec403080670c12180c30280890182023c99540c1859226045dc89ea811f0b0c044821f054601840478bb90112019c3048607018204cc0e28a8281830b0c044821f1216023c3268da8811f0224030806727620b0c10f86030c12260c0e282a32e990226033860120aa18143048a9100ce180482a86090c0e0b0c04780c50112030406d80f1039e2aaa078c0670c0241542e440dbab8a04e4ba640c180c2019c3009055080e0ae2044c2c3011e031403080670c02415430186090c0e030417a80f10112036c4fa408986d60222078c64d01e10bd6033860120aa07c2060c64d080e06f4060408f80ce180482a860905462a0403080670546023c3009055057306f4adf40f19b525d3a060ca1b1b52284a047c75d0546180482a864d121612246f78117022237940f88da901e1019e047838d0592019c4cc808f071a0b0c10f82b900c2242c060876305922572060c64d0572208c04791eb059203045dc856513f5030632682b91046023c8f5806105ea2484ab788690622030203dc07b168d0e36047806105724ec4177d56f05dd0bd63de86f705ea5b9cabf856503822a1217ac1c3038a0e344c642ef94fe07044f042eb967a327a0b7c7130ad90306317803b0cae335c3bf8cc8811f023c03082c3018a37bc08881170912178c46f80a1121603041ff9409057219340b7875d1bca494c4be8b47015a489c279882305d603c4177850f03862042177c64d0b8a18bc32b8f351eb224640bf82ee81e3045c4be9253022217bc2f185ed1d7210ec0af855509a656ec17a80f085df1ef4317864d0b8a403c70e8e1b1e7e3fcc55084e30ac50bae41183d11b522d4c3f485c5098205b417795ba82df0184161808f018a12242f885e30bda02846f780c107fe50240bb82b90c9a05bc2cc850f03862044074904b0a9e154416f82eb075e08ec9298c6d086a1414056450f8b320b0c06284890be2178c2f683ff281205dca768b9901d2412c2a7855105be10d417583af047645021e3c88b147d05be161808f018a018448588df07fe50246f781170912178c05080c1057219340b783c70a1e1afc65c81c3151d143e2878bb2878f1cf43de83c719b2070c5518ab31ed63c344428a928a1f070c52043c7948a070c5da416f90460f445a987e904d642f43c2878b254205bc14b408f80ce0f1c5dc808f0b325a3caed408f811e0f1c92893dd00ce2cac35f8b10878f018403382b92b7d0d766f8961f2186022a15cc2c301c20ae2182cb3d14dd0ae60338b2483af0fa483c40e185460312047cacd00cf01840db81bb037a019c04780e1135225fc4f293b1177247ac0eb89d881c301840de808f060a2ee4070835d27620ae435f8cb886bb16644bc42b980c206f40478bb281c301840478067037a3362047c2c3011e0f1c0338199058619341b582a30556001c2ac830517720384b2f87092a2e0d743ac807701560ae409d86ab2c020124a86848d0b890c1638e806083af276c35f40db8586193403082a3000e15641b583c7036e066440d8e7501b6075c07486e3049737c40b141d7836e2a6206dcab101b629d209cc2c321ae0dac04740db8216291a033c06700c206f40dd80db27ba278a06dc0672b92) (ReplayFast.packedGroup 6 0x19345174141976e54c45d5413398fa54c463840f1980e541c5fd40e187660d1c0e58d25244633fa060c6030182377c33f896b09ee256c8728bc081832f84b7d8bc2811f0d1cab889c92d9a34c2044c59b0c060ecc1a381cb2ae227246898f171181019e2448def0142178c2f781170222267c49c8ab5002900fe7a48a4b14a900ee01d803f00ce022420386f112160b0420c4089807600fc3788d1500ce00fc01d80c119a6242c06291d70de2096c07f936918320f7c316817119222f1c1a3890704f648742ae8dc880cf2a6401fc03b1216031437880c1155254cc427891b149200fc0f78d991a0500fe48580c52a66213c45d93690de2246c5248089199100ee060803f018a2aa430483bd011e412408c862b00760d9417a85990cb6246c42781850186058a01dc08f155200fc01d80c100ce03845fe816f1759038606283bd0c12306c824862b023240ac3a594410d460d4c2cc904f166d019e04790490c56504c554803f0076030460f8cc507be019a047caa902e200fc062803b0182023c6b28d2301c2323c5e2838d182d0386060803b1a462704649408f82e2031404780e1198a03c45fe40e1a8120f6c08d862f1da6453c2cc84ba811f03140b8808f198a2ff45d68cbb158e31ca047c171011e34646478bc510f6305a047c08f01c22e7c8158bee81c32cf48148db0811f58a43178067abb23b4a01fc03b0182151c6f780a111be045c088803f05461824317806100ce023c0708c8f19ee2f1465d90e301b5038630480e1198a0c1465940e18c12018407083e30266234432e859909e602b402f92f72a8a5872099c9191236259c4278b3d2be62e7c0348c8281c32f3464a8cff07ba036e1a38d4a811f30dc62d8c55189a0fa43d084f71055019e304862f1bca02b4279865d1232248c4b388c3011e0edc89f806718b5023e662808f18e5019e6d893cd192900fe54e8a6f13822a5201dc0c10c06019c0628aa92a660ef442788bb1236292401f80db01c200ea06dca49018a180c09983810112103c8248119068a18ac175865a807f030403380c5155254cc427891b149221344b3803f03ae3594b67403f818a54cc427891b11760ef430180db007e04cea0483db0236504c0628db1081e255c1a282eb1451036e0629533109e246c52488bb077a180c317865b0b3200fc1c0840f01120d1417a40899b622fc44eb8ba080cf0a8c0338def0222045c07f85470c5e237c050860301820184044803b01b604cc0a0906f2a650506030814f172504ce5248eed12360f8c1ee8f2881b7180c6468eed1a0e313c64280cd0d890226317860300c237945a380ad054213cc32e8089123625d442783e307ba54cc61d4067854637bc08881170a8e18bc46f80a10c060304030806703da0c4453e8a711bb22a32033c62f00c2379405682a109e6019c32e40c18266030448586f101b605040e18419818a33ec0b89369197e2e4469084190fe2306c649823307ca094220cc6bf1791050654b80db8182242c06286f1026657740a081c301b6340c6648b911a5a4e943f896fa81b7242c8eb928101fe023431680db018a03342cd8509075632e45c88d0e8283030437881332bba2a7c31791d701fe4a040468a9101b7166c27b84970cae246447388fd09da512c41340c18266030406d81c30282106420f8d651a2d107e6598cbb2816151c04684b317f910666628d651a31050606d81c3018204ccaee8d2319f60c1420c86510546106431684971836377c3a5814088330a8c31684f70cfe3062182c17100c230f45d68069060a166420c8bfd09662b1c046940d18e510661de8def11be03fc63982b1167a3aac4b58345109e2fca182c62d09ee19fc32b8bfd1232237c4b395de81b7030409995dd15162a7418280db15290c16a058547011a12cc52941cb868e249206dc4f713a218c433f865714a6246446f89670609030609995dd0182070c01d80db01c3359469340db8c5e038415180db0cc21f1c06685090b3605c432b8919123623bc42788f5266e14ac251867f1821036e070859b0c5e036c48d865709ee343206dc84f1a224ce45ef403b8076336c3e386310396036c1e3d40d2826023465a84b317fd036e03080db02e20f1c20f8baf08322e1220fd71b267221344b3971f20590f1e6388bab17f60e365d48dde8397018406d81710a8e32d45d78069267213dc24b884d10a6213c47788e11236247c28d865681b703142a38c3e8077336c0e5806101b61f1c2cd862d071a00ec33f438d97f60e3c5c241cb80c2036c3e3862d1bde237c07f8a4718e20e3c5ce40db8c5a031446f80db1869030609995dd01823594151838d281a02344d0841f0c5e072c558438d8266577406082a31aca0e34317859b1562292c4b888f91342195a1d6cf6b1561030609995dd075a0304a069413011a0f1c20fcaa5151a12cc52a43c7a09218ac2cd8ab1078e072c0b784f714a1072e2cd81ca81830eb40604419ad5a12ca1e3ca3b2a6228ca1d6c061026607b42a388df06220e367af8aa48623166c31795dd1342195c48c892312ce230c1e38f5f14ee2a141a383dd297d07b653180c514d6151c46f8a652a0e297a099c1f102662aa40f682c19a3607be8eb92810132494c6b2825b02224da41518b91018a03340f782c108ee33a2160c3f50c9652ec6f292810f9603140bb80611a52))) (q (ReplayFast.packedGroup 6 0x26da04bc5990b42025c67680b196be34e204bc61f0b321934044842f09fe1b54249882325a2243201ac42f09fe542424584532155006606d811701e20bdc28c86330cb6248c461891b109e0f84912922f027a025c01a806112864094af980190162033c0278968839b170485441c787d6025427c95a082df40bc4b381418ac2547208bc11719a504ce1db8db1062622e208dc3470f65045e0788aa90232346c1f08116823301846314117819a453a078c03b1649038601d8a1881b700ec15c4097876624fa047c031260e5d1a033c435012e4c94018403fa2ce485a01dc03b01c200fc9b48c9f007e242c01d969100ce1d94062808f01b62aa45eb817107ca08cc47f82511a11036e66983e50c5a1e02047c03f121630a2033c03b007e4da4201864b2976475c088862d1216018494080992156494c21d8de50062071c033969117ea29d404783a718f1023e5d183df0386182430f8aef12ea1c642798b2280cf00ec01f84030c9652ec940809923ae494c21d90ab02223794018890b00c2193403387d1074e277a044c5a119d9019e01d9691007e242c201864b29764a048eb8111018a026492990ab00ce1d9447f8cd280cf18b41ee8347155218240e1806704f623042cc88f92e5249aa01fc03f0076036c044808f022e046464b80f1078e333a08cc8df054631d208bc03f00765a4406d808f2dda022403081cd1932503446f831b023218bc04c8381215652b40b283450b3221c40e18aa5147e05bc52a408f811200fc01d862d011e045c08d86090266327ca06831b023203c404c90ab02ca16642e082790cae24644b38ddf180504ce46f82a318f1046e08b808f011200ecb48811b193e03c451c816f1499046e46f82a314d9045e047862d011200fc1f181170386046c0998f53182a2e2a099cbbf182208cc17a411b91be14545d2411780765a4408b8a4314b205bc53a411791be29d2047c0890076023c65380f186ca52b2047ccdb011e18b4044803f0076070c653940d11be0c6c08c8099215652b40b283450b3209ec46883df084a246cae08b8e8113022401d80e19a4e036ea05809d013242ac08d80c18b6a0592044c03f1a76036c0608609167a25bc41c896b0c5a03845df8089171503860628171235230a2060cd3b018201846f780ff0546310c1588eab06920a845ad40db9a76030401d9691123a00ecb4880c50266295a060c03b2d2201840608b3d12da228407089c103861e846f780ff122a29a2060c3dd007e018404781c31a2231ac06d8bde811f00ecb488ab081131d2ca9884f70c5a156a033c1c31b6100fe01d80612cf2019c06280c1011200fc6118d2f19322a845e88171071900fe01d8061018202240478067018a59e407887bd007e327c3e8864d0f422cf44b5881b1c62045a078c03b2cf2018403380c50182023c01f862f194e0efc30387c505620f945588bdf02e208ccaaf88b5123625943eb87d50e321dcc11e89f119e900fe1df8c31007e2fd41df8b3d0c0e25ac4b8895b11f241343eb87730e3208f431689f1181900fe31685590c0e00fc4b5897112b623e43eb87d50e321dcc11e89f1149d030630f9049281a0c6c08c89410bde026475380d71c4600548559552811f00ec04780c11a5a0226324811b0b6a14342c7919f01123eeca7e40c180760184033808f185e0314b3c8d3f155e32940b883ed0f8e0ac459e896b2abe2f72047c08f0181038603e80c4811f018401d8067018a59e4326875501c205040e783ed011e359470082ab205a25ac4b7888d160205c4149408f9046023c07841cf80ce1d540eb8d650796380464e8bd5097e0aac5b996c103ca073a0ebc823011e333a0a0c0610076019c06296791a76327c099cb3d12d62aa40b88117a3522f5a078c7bd10462852070c0610076019c3aa80c52cf21934203882301c2023c7008aa103863eb2047c7c90c3e05dc04740e19a7601f464f40c180c200ec0338c28811f1924a04811b0b6a14342c7919f1b460e4436f969c80cf187c2448def0eba019c2f781170222494c0ae8de5087600c41508b4e8113143456b407d8766072a033c4891bde1d742f6811702223ae201dc07d0c9a00ec03391d70222100c32594bb250259d4927899f01be597c4ef407d9216019e01d94012cf218bc033807d0112023c0608c1b01c233ec5e482cb1a4103861fa83c90a72506cb4b924f1c150306a7695ef17fa54c4659408f9a46022601d8067018a5004044808f018209f4060803b0112023c3018067018a18bcb3c859b2a62377c4b5895b21ca343a060c08900765004aec96791a22019c16080c4811f019ca008c2300ce0314047859b03d9023e033967918210226301807d0076019c06294010c5e59e49eb941b2116034c0369683249e494c3de81a924e20f6ca7680890266050466d957f0fea25ac6c291a881132ffc0788bec80fb00ec03380c5280218bcb3c807d1836075caca8089011e1fc4a988bbc811f345c11980e114b6324a044cd25179a33fcaec86be80fb00ec03380c5280218bcb3c81ef00fa1fc40eb80c080fb07bc01d8067018a500431796790466075c044808f05d61d2c03e8c9885d7576417540898466180c2cd808905d654c417aca5b19110bae68882c1adf634fa0f7c03b00ce0314a00967903ae308c2cd8c1103db5bec61741d7880e00ecb3c814f80c2) (q (ReplayFast.packedGroup 6 0x1da2169c5592afd0b2e31e8d58859306e465541e38012078a0e3c00f038d07f61d981fc85830004b6b4149836e0522070c3e101c10a4e1cb85ea84fb06ec835427b827a02ca10fc2c3043d001e1618006812312840484279827a0b22128c7c90fbd08f61df85de844b0f5438b417982f25c02102c4832ce5078e006926a839f5a7c3ff41c7802624e20b7c5012845045e971882327fa504437893690c961d4c865880681e30a74062401980322f5a01dcd3b02de349a00cc0190076071c0e780f1022e19840db86090c66197448d884f1ab634220e7c5c1055613fc2178204838f33b40788117036e182400c82a30233071c614408fa3264c5c6b681e303ca5acc04780090d0e514a08bc0190076117455440a78daa1bf4249403b80762f5a04bd31702d900ee04b85990032018405388e30232073caca803b068a0d941b78c9f1a3634246318d3916ee0eec15887770e4207243ec403b8032029c03080970b3204640e7803b054605ac5928d1b02e6166c6318d391852349c1dd87c521ca08cc1f58121022d073e471897b08364f5c069908b133e0c2c0b5804917cd04665108096822f44ec64f40a79a3603c408b8119012e006430185a5039e33b405381b72a8e34e2053caaf044a0d941b780a6844b4eb409082ab014d073e04b85a501e2045c08c83bb003233b455481b7039e0d141b2836f193e08945bb41cfa1ae073c9d6422583920c5a0e7ce77109a40bc0db80ff0242073ca8e8e24839f18cc0db963f1ced045e41f8097839e045c03080190f2a025c47182ab0e7a39c408c81ed9a12346c5bb872103921ddc7db41cf822e34e2053c3bb20a629d451680a7210e1f520b3cb2d27122c7208bc061022e025c2508c630032422c03080270556059c5bb409780c2045c0788c630c662aa468d8069036e025a08bc1170032238c6844167815607249cc414faa8e346a099c0b70275045e03080f118c62aa431981f1036e196c48d884f2a66346a00cc01919a503063908cd4814f0eec0e48132803300645eb40778242413a00cc14f0032181417f4019803201dc01d81ed01822c5c0538061003201dc0f680c10f2a00ec0a781670e42045c0e741ed80c200ec00c8077029e029c0b38721022e045408f899f27da1e5458b81cf80c21934b81873d104a405a0b3c0a7039d030607180c0814f053c30282ff00324f5c845807700be030c9be814f022e00ec0538b1702ce2c22053d3d72116534ca0d806d0106034c9be830b0b7650e49f184530916123c0539699044a3af20b3c60509f610842d281671236195c2ec85d70711059e46e88f50bb9053e03b8117003200ec0a78b11037a0f840b393f90ee63e6c687416780c200ec08b814f16220f840de8c5319f6059c56a8d0e82cf1ddc687414f82ce006403b811726fa4f5ca0d908b00da534c041814f06160f840de8633076a07b40b58345285a22e481781a3011a3a2c4a9943908a63af424787b1044a5a4a0f6c59904a1053e00c811726fa053a0b3c11700762c4208dcdd103f901de08b8019007608f4071807704f2046c906805f03da18cc0b38d2c83db2c7c564884126fd046e13c8077047a006408d862d01c634e40b3c3e1037a4dfc0b389630b3223e4b3f419387be2b7208dc03b00ee09e400c823d01c6483402f81ed165501de08b8d0304f208f41da8117003200ec030862d00ee24cc58881bd18a6046c64480e3076a483402f941f1d9e05941a283670b3221c460991af03921d1a03bc019047a038c90680770326018401d811704f22c440de862d076a193439e88251f56369408d8c8701ae507c4cf8291040605946fb804d0b82466a13cc01926fa08f6693823d0c0a0ed4078869f127d08f607881171a06045c11e8251ae0e252a11ec59b19f507f61ee963a82cf4dfc3908959233240bc1a2816683df1c8469441ed9b124dfa0ebc3d727021ca444e413386920b5208bccd300321a041d893db00fe251c09981170c660f840f6891303ae023498a41ed8d020ec49ed807f128e0f84319889f03ae02341af81a283af36dc056411780762b3401d8019128e4f6c19781330d020ec437580d30186021403f8117164e018458a8ae70eee1d0c8f1411780760a445a380ad054213cc08b8b06839f00ec5954133837a03c208bc32f00c204cc08b896311f22c54317910482672bac58c8ac10c5e44140e483531236248c44a88c326c60b4a08bc0612e0a1f52070c3ef07d6301a00cc01919a5036e05b80fa816305ac0b185c101f5006605883b70386006404680f10c6640ca06bc11301ad02c606d80e10c66006404683e1034640bc45c85cc812f03340fe403587da44a200cccd317ae036c0788019006a2fa4614403594ae09dc520401981e2006401a8aa881130a845bb40358cc2231200ccbd7155203c406d80190b32045c08c8035026602240588d2916be025a058c4010c3e19342868647104a55d4401874d1b6a10e4bb3854d01861dcc9cf8d38812f339c3048633012e34a2044c59901620222099c5990f06033c21784ff0daa122c249940f214e01240998d27108e327a099c789054253fc25f86fc819f02246934097aa0a1ae201ac0970eba166406780351a4d033e04b875d0232187c2cc80610c9a033c6738cf10a1a04cc63f812101ae0a844118eb916c61c0c8e9820328dd033e08c860909f2) (ReplayFast.packedGroup 6 0x200c68d81cd1c5d070e32689b927b6001a058c00719a619344dc81c327b62aa2003ccd3011e349c323864d1372202468482090de2065415c8aa90162318c003829d2aea10043a68bd7100636d427791808163334c404864d137208240ca8aa9076e023c69386f105722c946849113193e0f741a380b118520a746ab8bd683db144c00341cd8e5e1ca46da4195a61a25ea058c1bd07be14ca047c64d011e02c41518a348163023c15180b103da202432689b918c607344908194839b0bbc05941959a361a7c047864d137202c4631829d17ae0f440f68aa9101218b44858b25062612fc68485230c4a2d143f48c9f0f0a0f9c0859207170e232a067c15d2a1902c604782a3011e242c592864d137220240f68aa9036e02c464f829d17ae033c3c48d0919a6061e1758088819f202432689b9080218b434f84bf1a12189468d90d50ee61f943f4872f15f643b440192070bda1f8a058c1ed155206dc1de86090c9a26e404784011012334c8e68ea90162216c3ce884f2c72200c14e81870e9a1d3c2f68bd700d22274b548d090e5e1f8c90340b1ab12346a047c19503da2aa40478a030382087c631914d019e0f2c40482090c4a1fa43b984eb228a214444b862d0b4620a427990fd0e3219c45eb80b1018e0ef43048c9f18520fc41558233083a13e41a282d705b20aec15781c900be1b745b5911516c5065606783f7011e087c0f6862d1012280c5548c2918c6168c13c88290c1213cc3e18b250552192c3bc9117058e0e9c1558d690ade105c6ca8b76816307043048194811f023c0678809016239d41e5914c8163023c0f68aa9193e02c40628b25036e270469d40b1811e30a464f80cf03da2aa40b882a917ae2b1c69d408f819e20241fb93bf18c6033c404834b1cea0f2c61481cd0eca2c941f582a917ae0aac5bb81ed15520e4c1b283f7277e18b40e4808f260a3db469c82c501fe0cf4008800901621cb2047c2a9101239d45eb82ab16ee07b4554839306ca4efc316833b06721e7407f829b0342346c42d884f05c6030c5fc8ced0e06023c29f434b9012033c0e68765185220241fb93bf18c60aac1a5447d8e0653521a5cb77164a135c64f41cd901207340db876516490a4e0e482330f8a0f941588349272e1f4c45741cd83da2aa2067c0cf03da334c5548609043e280c61484c718c506562d1834a819f41f46698195193e19342718b2503da2aa43048c2907be12eca81855910125a8442d885f10ba40bc427888d106e246481295f30186017c1498d1b0c42033c0e68d09121e1e7c5eb874107aa43b4aaa909e819f033c3af8cec852720241fe82930c1230a43e4862d0b361424a99848f0cb2318c68484b306c60adc1e890fd15f627bc1d7419599a607b455483b7185212ec32684e3164a473481788b9032a2ddc1ef9503101211f468d892122a6318a23ed1cd10ba20dc08586091852166c2b6847d09b60a9c3bd8bd689d7166c86a429b853654ca25dc1ed0c5a2024329865509d6203c0e181bd2b7e2ab40628779222e4a048eb93690f3a1d0404680ff193e12ec48a44eb83da13ac49d44f7a8563b42276c5090cfa1084ab688e889d71934271c8090eca28d226bc34909ad0b161f587c502e20684162964089af0fac70842d385a6336a022c459244e01140d444d3a4a606aa263c3df17c50d2e084834a856b142415a44c1974a01a464444bf8c121ee225dc8a3114a20e448094e089671d0426d960d100111766f8974283db07b49ed820903da4c349ed880912f507b622e8209229a07b422ec8e32a0507b6404950307ee0aa422e82ab277e1cf45eb87951ce234e40f68c6289471ddc294448f8c0a1a5a241c735257911de1e380c508a74b24554442594320e1c52c441f838207145404419a7b60e021f4c7f30c12426c472419f833e2a021e4c03512b90f1e01a8a02871b00d44f14389a116009c4cd4381806a08221b7cac315b1046668e80cd18c9045e27c8cee81e3400c7d68651201501ceb8d8c0707ca31f201ac019053a00641548cd3022e30a4003807301e206dc01a860900320254500922f1a12166c0408d1b01d2073208bcc631852334c03980f1036e00d43048019012a04648878a0124b234e442d8d0909e6213c39a8e77257a10bc68d40f180320aa400c8117058603c4592411786de334c00c82a7022e2c9403981c326d2327c1b983471d050dbe32688230eaa30a466980730386528c7d6431786e605b2122d253218d04661db83eb0c6606dc887809510b64164188403599da006414e8034810f1fecb9c403580320aa40398035036e182408c403580e6006401a82c3048a03c418b862d06262bfc3a18ed2806b334c01a80730032070c0438b24822f03c457440878c9a021c27c8e1e810f4a0404c91d724a6277c3b2873520e2045c6f6808686bf09443f6403599da006414e8034820318842a88c7b0a9900d600c82a91a7604040398609006a30a2080c10100e50cbe24b84ea862f16840038ae8862706dcb0d4311837a5662182c3b326d501ce00c82a91552006442a90b1261a0a744f3830500e60c441898a01185630643418d988627303c6858cf910b24392188cc2914023142039caa9003201cc592430599a60c140de8b24860b00640398aa882ab0d8c0aa42ff8c3e2c8a17bce591cb50bd6974883485d70f8456842d58ec6)))) (q (q (ReplayFast.packedGroup 6 0x22e44b38633009e4db43ce94410e82018c1f08311011a26d407f840704f61934411840702cd013e00c81ed04f201fc0938063000e18cc03583b306aa0f84188808d00ea50b446088f9136a040c1648725080e04f4048817d04de1934411827d0386498426f865f022e075c38d8d7527021af485687730a8a152c103804e824f001c0f6863300d60d541d9942d1172259c1f08311011a26d407f840704f60064031864d1046049ca20936d0e821e740b3c13d27163e0ca9b8374824f0064035800703da18cc1aa83b3285a230447c8fa51a4501ae0e68cd2809f3fa479a83331e7e013c00e806b03f501ee0f685a30ab2006413c813d00c6001c326875d01420b54590882100f6171a068c96702cd018e61481ed0572018c0628007024e03445544127839a07b415c8063018a001c09382bb1bbe067c4b942bb87da001c8a2884d0e96415a093c0190eaa07b413c82b9000e19349ed882122c1018e15d8adb0576001c01a821f15d2018c162812707da0aec00c800706de40b44b5907f142d0346068914480c7001c01a821f05762ba416281270c620aec0038063039a2bf2031c74b00c50b16003803505762662093c127057730a40038db30573006469d427d803234ba106c0191561070e03f84ff038506f600380350032282a0ddc01919b5049e00c8b2c81bb049c2c84019803203740de4019841a06ec00c80070c9a00d42748380837703740dd81bd921603120ddc007006a03740dd81bd038a264a0ddc007006a037400c8ae303762712106c007041a02ce01a80b2841b037463141498c0e001c1aa82b881bb00640a480dd083e03740a48019000e0f220f8c0070719052600381ed01ba08340f88aa90c1205249648edd164a09f469341f181ba001c0f681f11552346c8a285a706f90376003838127b6037213ed4c30c45082603f84f30a16174c24d82091635070e2e9849b041104ae003841881bb00640f680dd038a334a06ec00703da09e40e1812b29b60374b328d1a81bb001c0f6812b29b60efc0e180190c9a037413e82bb07c20f7493c8af28577001c13c807f06aa536c1df86070c4e04f420790671176230438c895b11f21f54317877309be19742cc84f309a217d415d8b1729fa3e3215dc647059226d407f85910f621ed43d58df9192509f6303800704f200643268cc115fe49e463c827d020a509c42d84e10b3216ac4ad84f3240632ba06ec00703da04aca6d83bf041a0d5431782bb0c0e001c13c813d01ba59fc32e8b1d0b3227a4279942d1176256c9018d168577001caff42b9abfe0372106c01919a504ae0e181ed041a2cac09582b91a9230ba15cc1ed0386006466c83b306aa0834595812b000e09e41ef840f117a212cb3291d72826348407f8ca50b4e4262095c279027a04aa106c1ed003233641d980070c9a18cc39282c9057234b2104d5090b6610bcb7f90ac83270f840c9412b8032001c32696650255070e0e181ed041a08241aa8007027a0b0c00c864d24f20dd44128f82838707b415d81c315410aee00384528413001ca6d827900322a0466092c91996109c1048cae841b07b400c80070c9a08347d88aaf25923b7469683dd057349e4652429b800e21541c04293800e00d2106c01919b107b600383c680330a8c00c41c3800e0fa46934019800e00640e180c5185200d41c08383043e470c32389c715ce001c62e8a670c120e1a0e1c1c300320e0c55441c38032001c0e1827903824b248a2967d23862134323892c8387006400381c32cfa0e020e1c17d000e00d41948007006a266400c80070702470c32380350c12070c4de4019803204f410f8c6303da006413c88e3155107b600c8d3903da09e400381c12a8e349c106820989f25d220f6c1ed000e006413c88e308ed07b600c820904f2238c0f642098032001c13c88e30411083668d842719d908269648aae83db181c00392c9084900661548018839b001c47183808033001c00c8a028387001c1e9408f868e023a0dbc3ad154102c621084a2811f0ecca874065a3264c5c0c84007811e001c0328c63000e0aac05841818f8e1f1469f40b1800e2024058818116ee082450188e30ce20d5c5548bd7041a18240e087a7193d060600380b10796070c16188091cea0654a6282a3083a327c5bb8b2515520aa461483db02e606dc1de956503da2f5a058c00716ee06040e68c9f0162280c8f588e3155218240e087a7255d02c60e68c9f069202c20e1c2c3068a070c1bb8b77041b001c0e683cb1012082450188e30ce218945548bd70fd20ef48a280c703921dcc98d41cd90124534889818083872ddc0e688090386065400383650302359415183cb05860aa4ab28b2515522f5c0b983bd193e0f9c61481ed856207246e282c30466113c9cb820d0e3251c20cad3db0329073632a8007038606046b282c305522c945eb81b703920e2455441c3800e0d941a28b770162327a0c0c08f1a4d02c61588007229a0fdc40482a905462f5c3b28c2907762c940b9829301624eac3238741100626ec3ce83188163023c69640078c9a28d4047864d1372349c00380b103da318a058c0b119a6202432689b9000e19c45eb808f1a4e444c64f834703862aa40e681811405073666981c31552023c69380b1000e1bc459288092226327c1a3864d137219c45eb86250c8e0e2c61484010f06) (q (ReplayFast.packedGroup 6 0xf8c3e381710c2a203409c41038c3212c207ec6110f8a18e40b9849700af377c4b5896f12e222cc41c8861028100fe003803b81fa00ec01f93d90682204c28085030b3216fc0588aa918c6349c02b91350e8234246768d1b0c2604aa02bcb251a12243c614403f807603f4693824307b200fc3218aa918c62c9469c81b502ce140468493a508aa346c4049332807f389c70391d700ae044401f403b9a4e00ec0a78d3b0c3645647038e271bc2040a0a7c03b1c0e389c07e83b50302049c0a7817102a631ac69f8c31194e348c119834705624cbc0cf415381fa00ec713814f024e054c030881d1c2e01f46448ca5274a324a0a9c6451c4e50f46348c3918ae22ac59e8c5312da5b8441b93411895053e1da8ab114d22abc53a880d039500ee07e803b1552053c5928c631a76054c28081871a11054e0da89c10f8e18e41f081710c36054c40486770cf2327c2f685990b7e170c1fc8d1b19da0334284860f2a660e3c86a844d109a21446848773205e23f443f88f70fd21f948f481a10ad6139426c853107261cbc07f879d1f321dc48a4834282a7054c0da89c10f8e0f840b88243193e068c68d860f2a662134817896710fe47a427293b283471d7430d85bf2dbe035c33c85ed0bde093475c80b305420794101847d16ed054e0da83e11ea634220a7cb2501fa2aa469d81b527f630a201dc0fd1552054c030881d164a06d401d85bf029e3484a99906d1269053e0da814e807706d47d381b507c200ec93f415382e20604574943d18d231ac1f08639036a185409cd27f205e259c8f4951d1a824ecc2b384e511dd049e40e8d4e807f4a0420187cb02ee00fa07ecd2701fa001e0038d32807f04e401f40fd98c6049c07e8aa902a634e469d8ded1c0e191471396df0eca327c68d88091eb5067e44991fc82a734e469d8153053a2f5a0b3d6df1a361ddcaa390d5101222620a9c1670a02140c5928c291a1233b40da815282cf2c9461481b50c865b7c0b388090cf2132c2cc85c3056a33ec0a98ce482cf06d432196df029d054e31c910f092e113427a8095218105262388cec824f001c699812718c5050631b8ed10e960254278412781fa049c5eb412b819a13b2093c3e30fde207469c80611552349c30a8127164a06d4aa395431a3616fc99986171f4e17b40e98140824f1fbc713829d0f7a327c61487551a6a52f207ec0fd17ad045e0da886481fb318c0038d33022e03f42df83411a7503f669d800707aa34ccaea83d50c36204c84f87e90e56504407e91e519e5045e08b8127000e34cc2df9179164a2aa468481b5092e1d146d9874b006a0b2a093cd270c6e0f8c68d8b25155206d4a99884d205e068c14e930282372c540da8a96822f001c699861b1bc2389c14e91591a4e040e22c80f18fde1d543de8ced193e30a469a9344818b34246768c9f11d630a2059c42f24761f6c2a640b1800e34cc70388130ec902863fe87b52b0101ee6ee93b50fa651ba03ac3b3023501ae30680b080c737745bb40619a72013e669880d1a7500d64049518803302349934007800e00d400c81c5078d00660038035003207041e340199552073400c80631a92332400381f104f221540308c41009e07c403181bb000e25149478cbf095e31da00cc1cd03da06ec0318293043e013c6008019000e0e043aa864d0fa2208434083910dd601fc06283bf0c0e0fb43a5902d12d6256c3eb871900d613cc07892b126b60b340d6406b818a001c1f6874b205a25ac4ad90e512e223e400c87550c9a1f44410862f0c0e400c32b8cbf1fca5632031c2932c5600d2027caa9039a04ac66a4035800e02cc63180630546334c02780350c12001c1f18edd078d013e0278aa8806b01ac0038381006a01d430483bd00f606f48a280c710a2225c0dd83551dba0e1416b877300324984b8694fd1a5d01ee00380350032168c505406b800e01ec318806b0c12196c48d884f228a0f1a035c063054601aa048d10d254501ae00380350c9a01ac03180191046522a035c007006a01aa03dc0750c12001c0de837d228901d6027820c80d72624027c1ed04f209ec027806b00ea168c2d58c5f0386312a03ac0910256013c0f6827b00f601d43038c6480f70a6c02781ed04f62e52035c04f03da09ec9b781cd03da09ec027812b0536311403d806b000e367c048c04f03da09ec00c8c6680f7180c3038c5880eb01ac1da83e30c62001c883406b839a013c0f6827b1881013e02781ed00d60d54203801904f2018c003864d00ea04ac410807b012218c44df88c111f202842ac81c30412197432f86070b562c2a050c06b03da02444df88c111f2001c031801904f2101c1aa80750c9a04ac410807b009e2c6c0a98b268123001c031801903da09e4035840706aa01d4326812b104201ec0278b2880f712bc3758f8305420dc203ac04f00d607b4031800700ea18c44df88c111f23e9403d8d49162901ee003806b00ea18c40f68355076651043a0840704f6006413c813d00c61934095882100f60ffc05081a90d021bac7c180b7072a03e48d3813680f704ac00381ed00ea18c403589bf118223e47d2804f163205245894075809e006403180751a922ca203ac0191a3e04ac00c81ed027a1744027806b07660d5420380070c06536c6988b2f0c5a01ec43883dd1951013e00c81ed000e01ac1aa83b3285a) (ReplayFast.packedGroup 6 0x49e8af8ded024d0df695a84510a9e1d9c3c9437782420dca1b8c3a9116102fe30b80068073001c0b680390bda190c2a8854f0d6e111428080811f0e1c0433c4039a6ca00e415396df0cea1c0c40480ab26ca05942fa85f90a1a489c05f83cd06e102fe0b280bf2dbe02ac05485f51f6a005408e816d054e0aa41b94371804205b4ad8837104da56cc874836a86e346d41b5c4fd19d90d5e9ab8443208a46821a5c2a919a50d2658881b515210cb62f39274862300fcb9542b3a00a404c0a48ff0847b1864265935b0bde4d6211cc5e70de908d696093ca83e70cb49c94179885634220a0cb25026306d45544109807e334a077c6170c861f2c925845b245a1a343d88179242e04c49a640cb8c860e7411a82392e664bea049c3b7036a0f844da81a1068a216c857816c80d7140c2e18308809f34e400384070f8a2aa4501861d267a01645eb8c63009e01ac4a380e30b7e4fb4684918700be184439084f311e2125c283905f264501ae631933d17ae18742ac8d1b0f2a14243bb8093230e16642e18ced00d6342403f86eb02c2113405688fb1fad013e554933d17ae18742038345068e327c1018d1b0a1218343bb8093230e16642e18ced00d63424340807f0dd61f041c880ad018630a404683ab0a5a08cc4048409009e526447940938a12140c2808ced1a1216740354059a7be280a00cc0070032016464f834f056604f42ac8135080e2aa4592961303722174361884b02822ee406193d11a35016600c8aa90c3a4cf45928bd70c72041cb0981b910ba40bc41b88b900b234e40498643019620246a88ad30cee16643ce85030ae203ae2268cec8197584c42d895b0e4a4dfc63193b11a11024e69c81f31a750166b09902f117206e41f093db07ae3424a968d3b00b2346c077842318c501663e38722804b318c0658a968033001c012801907f6270c5544019800e009400c8c9f155204241a78559027a08f47038407267a15643de8c291a3634ec5eb8bb90f8e1e8463183751be61352012c007003204f42ac84071552346c2578bb9193e00946318d3b00c24a3a012d1d7061e375c940809908061f2c322861d0dd61e6200cc007003214640bb813d0ab2101c703864501260fec8489119024600943e58b310a2e08f4554861d01d60b542ff8c6300b2445c40489451a7108f64318310804b0fec55680251386318c03089451a79024e00c859f193e188c3228e071a762aa461484030c3a4cf4b3a94bb17ae34e404982330c1a08f463140198fde18dc55480071c0e006464f95110ff100660038e0718524cf45eb87ef080e0fec4e1911900c2006219ec61b1ad50cce30d8d668597001c6ff8cd28483242c3b2411182224a0404c86f11bc2381c322876505960ca4199861d0cd600fc4be89cc82234a0404c91d70222381c1228e27261202c437884030f96378432281770a02385c08196791bca5b7ca21815d007e09042678579067a22dc1564241a3f60d241e681dd04820eba1a4c2ad238a515219ec579087a59ac1174333a3ae4a0404c8e07048a1bc48ea8e270c8a1d9417583290cd613f4153802d24ce0c5a194d1d702224a0420187cb02ee0ca44a69216865305dc813939d22c90b4eabf82d3199d0c662dc8304859719141654313a3ae204c1a087790b020c4694084030f96381c32281770c36357c9ec88130682462c28092370b9601643858536861319e4ae38672860b502c56b85e50152457a17fcde10c8a1874a6980df249e2cca0f0c503218a026404e905b24a6170ca078d4d005a0782177d0c50c8a02a44a442eb854e1c0a171c6450f350b661db81bf2cb50b5e30d85cb22bd0b561fd91190c8a06b4a098e070a02040c09485ca859737b4b6f42c9856e1f3c9af42718c7a5212047c1050372023c13888b90bb656ba163d69906110b160aa92a685770f049c3824e85731a1ca7c42b597b63674686429ba25a2c3a149ca41110a2a3a13ed1311aa509ee7158df12b5509e617292e32d7d09be6d3800683b7076cb55426980f25882126c3b926a9007e292801e843f190c33d867283eb4b4c1eb92ab211503161e887e90f0a1dcc10f8cd307a22dd43f581f514060dac9e185c3125e1074af583f3018a2c5468a824d1a3d031606287551a025b946738e0108423fba062c0c51a7507d668d87eb16ea09bc0b8860f019207d469d81b30192183c1f782691a4d07d658d8b0f165218d424b87c703e909be3f58b7504de2c6c50b8b292d620fcc1f8836f0ff22bc2137c7eb1a7618f40b987c704de3424554860b092e4cfc06181f484df04f43f58b75153e5ac497283f307e21d546108e01026a5b945f294e6849b30647ca8c9e843f190433b836919a5087631d9326841b04f40be95408413140417f42078c72041cb644203a7da038c2df941f02c907eeba1844283e3569c82341ed81d2075e3c6855083a720244dc913500c107361bd81f903d2012c7a341cb86f60874025938a838b06f454081c3837228620dec1bf037907063218679278a19da0dec1b315fd06ee66c81b9037e286a06ec7b501b906a63d89456834716dc32090b28253026412d84030f9605dc59881230252145c504953d0bfe1aa4a5986fd0e1a18a20cfc6f11039060605682a1218d059e9748e4082a70edc8bf8dfa829f100497d41418c3a46e209ccddf20520c12095c1b50c6e))) (q (ReplayFast.packedGroup 6 0x11148c7898f0b6236fa07ec0fd2e3a4a4c39b407b809601ec0dd435186b20baa1a5ca03033f067c175432f964a06e46694327a962476a18bce5f1cc611c47334305879a521ca2292dd219e4a2217bc1bf15510bae0de8a7e84d30d641a88c78846f3f4c7ec84a91e5507563de81d4840f1ef40e18379223a06940f481d59eae3d1c0df81b683870d641a78b5083631ef4169812f1d9506961bc82fa833f280c0df81c2828733dc64187a119fd046e72c82f71d16050c73740b199fa440c54d406b80d602c46608aff1502332c0d9820681632bfc1f58c0280d71d0c1dc840d1176213c55481bf298100e624884930092087c343845e800700e40038003054e0a7415480b122b2186c2818679033e37843228e2700d606c4092849081630aa46698007267a0aa455480390006140c33c8809053a1d0c05885e3230e45e408d8d0881632aa41db85030cf2202433981270c02104445c88bb205e213c0888b2481272bf466b83eb0c7a02540d2874b2925000e1548cd30006024c14e8039000e08dc93381d5054e02c46f0845902731c0c1b540b184d2000c14e8039000e08dc058813884d3001c99e8aa8846f040c11b41d5812602c4003933d00720a745548c6f0c824d9409ccd090e86046e59283b7036a104445d884f2206030c0b68165068a2b7a049c0b1000e4cf401c8003054e0a74154803f18c60c141d987430126046c5b58b1518320d4ca394093854e0a7415480030072001c99e80b1007e0c141348da1089619049b28d0918c60c9c3a182eb01264f2c6e6861b088620b4ba1816d02420d140ea86cb16f224a459340938c161d0c63183b309e6024c1a2840d0d9622e445d88e7109e04e450b8a570c7a02541974139aa6606d455e8ad9164e04e41a08b28812705b40b580b701f600ac07f8e97157a28ac31e809284d300fc32093650e06318c19384fd088620b4ba1837702d907565558a57193e55c454b40b1800e4cf401c8003054e0a741548809044a02c401f8c630c820c1485f85e50c360754090811f04d21c0c19384fd105a0c5a193cce316c62c1c4948a8684d3202487a924b1af601820eac1650b22163ca8a924c816300e400388090cf202a4055829d000608949338269016219140ea864f09a502c6001829d000e2024112926704d200e433c80a901564cf415382a90e0602c403083270c863a6433a85e71f6a020c676922709f902c6404861b217e02c45544327901201840a0864316ee4654a6a83631f8d0c7635b928c85bf11cc78142378a0202047c38833015a36b49ab411187c257cc0c2805f0186264405640f196fe4b0c5b889c116a1032e1ea8081090602b46d683568073001c99e8003054e0a74154803919a62aa42e185b9007e02c667683b70e861c0c5928b771a4e06d4058834506c6102ca9c8c9e816352ac8ca8da10af25d1a01cc039000e170c2dc829d1c4e378405884591a7603c469340398552334c003933d05522aa41db8171053a170c0658039103a04443a188090cde0a9c38185b900062c940da84111176230c427895b16ee08dcba38d1b1a4e34e416f860f0a1218e43e286ef28ea342425285e085bf020447d80ac846f001c2e180cb055200e440e8111267a16e401f86650cde0a9c3818003053a499c04080ad046e0a547b942378b8615e41e68e971b5a4d5c82292050d3100e601c80cb800e170c6764039853a000c00385c3044a0aa4065806100420a9c38185b9267a00e401f9267124e24c4334866328fe1164347868d001e004424f85171b1617fa112c5010102385c0568dad047900e600385c300060aa414e82a70196018466c80390b724cf4933879506223c5201cc5c30e0616e449389310a0202a491e9269007103f6b8e8ed508c63b8a065c0070c86132c14e8765054e170c38185b9267a000c15480cb01d203f4105cced2e8e078e0a08cd2824f06d459240fd85ea11041c8973481d3466c92e8cf28007000c2df800680070aa40038617000645e49e7405798022bf46648cd71f2a31da001c00301d2038c15480fd021100d657e863d1a12125c53f86131992300466b8057006a23b202bcd0914fe300457e8cd7199205c430984970f8e015a07ec00301fa056c07480070c2e0a9c14e82a923464cb4320850d261e164428188090dbe0dcc010928b0f5e0c7c19283710eaa207411285fd230903f600180e9000e185c07180e7054e0a74154816b069600fc8d1850d023e0484281820b0e064b1405fce9716ed024607081a48073342457e8cc919ae03f46004003817e000c01c82a7053a0aa4048826300de09540b6816524a63334003879b0bda17c42f986430aa210141d782df06e502460018039053a0aa400382e30a061e6c0b68165234602b42f98245242a08dc65e8323230a461a01cc29d0016002403c80070c2e140c0f14003854e0a7415480bf0072002403c800702da059409380030f920f541a087030eaa0c74018843f06fa024410583731c521ef4a8d84590f0e1b94b754091864e048419584590dca02421bec3d50e565c3a048c0910d250c76ad892b504a60dcc2a7831d064649920f1d15f2951049e28081e2800705b405f8039054e000cad8837c80070a9c15480bf0072001c0b68165024e01e4b4d80031be20d8c0844003a65a1904286812110120dcc01083cd06e209b438c8003243d) (q (ReplayFast.packedGroup 6 0x54842e5881d245a0de44c78301077607e203dc0ef0706000c15382a90c2e150c2a0853500f6433c086837900a20dea086d5270207463c4c7407b8a6a15042a1800d2346185c077800107064cf400182a7053a0aa4040843920e202b40818677038201ec03083790219040e13e88090cca207401085ff2e26126c55d810306f2263c08dc1c304d22d6a081c3fd23ea5c9cb5d40ef801a00041c1933d00060a9c14e82a90746040c07787030cd604b48d181351b7e046c2a090cf088a01441bd918f06ed04b60798081015a36b486393572491040e001933d07460a9c006800107060a7415485bd0b6e121c09a8dbf0206046e0408dd30159040e97396170892014434381cd06f64e0c74b40ef854e00340008383267a000c14e82a901de0894079c44325d2371a077c3a30c2e468c2a08677038204d403dc0ef04c2099403d87e900c103be3f2806100f6097c9ad90ce80f71c0c028837b231e1d241ab4051879a21da006c00107064cf400182a7053a0aa405585010a06433c006866f0cd2521c331805100f616c43818dbf060a46d422283810fca1a1c9048805270601840e5407b80a200343318501290e19a43378503219e02ac0008383267a000c153829d05525324220926721e208141c08687241220149c1806100f64e2a028c00d0cc6140c28094870cd219bc86780ab00020e0c99e8003054e0a74154805129921104221926721e208143438009041e01eca6a81cc80a34b7413e90cf0a6a014413286b306a60c0418182b706f101461c087e500a2018497d955110090146010810d06e242341bd400d8a02140c86780ab00020e0c99e80030552003408d802d105a4c7429d84450c2e1a1c34480511012199c010837104da0e5c1e685ff01e6004c24f40518c2e5aa433a864300c20cbc74a400d8a02140c86780ab00020e0c99e8003054e0a74154800d236a110c22286870d121ab435b938300a25aa403d806fa9aa2dda028c4450d6e48242218617236a433c4048667004201440379035026901be0a6861707020cac403837b2c0e2072028c53b231a0dc4846400d801200b46df91b1029a0cac006926706f5003681a932d0dda03bc1bd881d0e02546a000c00302ee191400080ab015214042819119035606bc867839d07020fec17a91b50c2e002c18785b10a1a4cb4128921e8003003408180010c8a05dc00182a7055201bc1bc837b13aa0fec1e682b7005a5094181849f0d6e01443e593d9070e21d487495a680a3040c037817700060aa4153800d06f20fec1bd83cd056e509424f8645035a48cc00089d5005a0c0ca098383267a0a743aa830906be2364909912708f2121c335861b00c251bc61282f716b1003608180010c8a0e0c99e8003054e0a74154806f001a098c03c80a51ad204b4028911903560d7c9c9839b28324ba4b0b82fd090e06c474b8206801b01bc08180010c8a0e0c99e8003054e0aa4056812d034a0d7c006866b0c36018414c8381035a0e8c45b837c85330a64421873106fb463c766400d86be19140bb8677103a1f241be849f0bfe0e2412b86b32b7a4bcc22485b70e6200340168517231e1dbc4c781a723090e261ea87c90c8a05dc1c0928d035a15ec893435f8c8a05dc30b85410a6a19dc40e83d506bd06961548003267a0e0c096809d00de040c000864502ee0a9c14e87cb27b2475c1d183890b7a185c2a085350e06549c2ff918f093e1a341078e9703490e268eb83a308061f2c322817707120e3422094b5071e16dc8c7830f1662451c1d385ff0cd62b4c23f80be874f127c346820f1d2e07a472e438d8f9619140bb868b0d12451c24f8485246d0e2620189d5089255ac087d209021d04b63228033061205346c091d680df01bc04c80ac820700040018081020602b404c812d0e6610e4218843d070255ac2e5412d81020a9c05680990c32000c154812d07120e9c1bc438980064cf4081812d23ae0e8c9ec8081054e47bc000838305520e3414a8e9707110e8e2a18d8087130e241c7c3cd05f60c042a091b6871b04b48eb84030c321f2c04082a70c8a040c056809d1c2e47bc0008383267a000c14e82a9242e47b4bab847f23ea3a5c15286e1097a22dc1c4d18f034b069472e42d7818e2aa20d2cb4d018e28b2096c29d0eaa020415386450206385c0008383267a000c154838d103a0f54838873504da15041d18d8107120b5c1c7923d025a0de40d281f903d23d447a784db1ea90e2699e80010c8a385c1c6800302060aa440e90710a823604040873507aa09b41d182a7015a02648f78383053a16dc21989d51ade0de40d28389040e06c2000c64502ee0a9c14e82a90002097c130825304ba1aec01792b50cf60efc8ef915f0cee35bc8f780ad0132027492795ab0806069c3aa8511088e4b9c23c91ed103a1ef437295d6877f468c7e28446877b0de49bd837a877702b455d8e96875748f407e43a793aa10ec16a438f8a0202041538645020602b470b838d034e47bc001829d0552207483885410b9604b47de8388871b020415491d7035a207439a83808713000c15382a906f23a5a1c3c3fd1d850a5614a80ac870b140430c82a922f2461a1c1c00314050e061c8944c86ef1a1c95a8543131e4e0c74b835780963a0a0e6c0f703990d4e1bd8a0306a6463c2de85b701ee11246df898e86a70dec50192dd0882) (ReplayFast.packedGroup 6 0xf4ae6879b053a0a9c001933d070600040068051014a01040d3804300d6095c130826500620dec1bc8081a3be37a466f406b80024af40bc40318d2a00c48c781e92a9100c61e6946521be04da011c2a90c8a00f41848177001a000499e8003054e0a742c087bd02460fec18d832b066244649b082c1249e00c4011879b091a0c9c07b402380461ba201ec64502ee0aa414e82a700064cf41c18001001a01443a092810806475c90b804108fe43d401e870301fa2d8ca6a8f8104a60b9c1bd403da3ae485c87a92810132445c2018645007901463a081c50c8a2aa40df80ef1bda4a0420191d7242e445c04c90f5005e00f63cd803d091652d42db866b252a04a41c6402f99da008e38180fc801b00041c1933d054e0a74154800d004600bc904913d00a2140c051928103890146006802307060aa40288ded065d014699e8383004633b4153800d005e0a74904913d000201448ea80fc80a30aa40e2402f805e008c006800107060aa40288ced065e47546ed4051805e008c006800107064cf41548503038a00f68eb921721ea1232017c0011db20a9c381802f0a063bca017c00d0c860a9c381879b08c2008c1c1933d00060a74154819f2502475c90b804305d201aa011c00d004600f40588e9109e6000c153829d0552482489e8dcf00960a54a6a802f295500f60068023007a3a4423882a700a22d8c27986e7053a48249ec8081248e34242538e8e81030a9c04082950002000c15382a9257a44cc12b8261077a14fa028c05101630a9c5bb40a3891a124c36d85b724410146279829d0dce000400182a70552012c14a9481091a5354a55942f005d012e00182a70552095412f91951aa60ef201ec0011d0900be12983bc804700047428e891d221404281800d1bda1f2c14e920925e20a9c37f802f007a0a7490482a70dfe02a40558e3b1c92008c2568e8f04c245ec46b403dae8a11cc6a9925d0db63a2cb3087110d2500be37f8e8c8047302404a8b04801b0e0c0068645005e0aa4011400d801a0a743aa80011db1008e99e81c4801b00bc14e875507064cf400182a70552014427980a3016233b4184824306f60de416182b7001a0c84191832507f63adc73d8f11009604fc735802305da3c0c10c8ea480471204773803d11a608ac43380231d4900361618d7f1afa090c16d91cf1d4a391c00680228163118423887031e05028e1c18be50146118423784631dfa48f477340a387062f942798001267a000c153829d19da1e6c0358da1008e439c246406b97ca090c75b8ec7029639ac05b80f501ee01e40ee8e471d4a12a485c4051853a1d54779802f053a1d540008383267a0a9c15480a90a060144676870305be376c8648efc80a306ac73d8e57033606f450b402f853a1d54748400d919a448a000c2a9001a00bc0518309005e028c9b2800d00664b9c0288003267a03dc1e6842d229602e417e834500020a74153802d0ce619ec904861b018619e4404838305520de4916806b19b206ec0c984131176213c0589069155d028e028802d001a00bc33c880900020e0c99e8003053a0aa42f885f30c8619046a280a3068a24ac07880cb1d220dbc70080e1108a40bc45c841301df5c7c66b40cb819603ba078c003026a4144191894e81df39ec0a38efc81470a746a286410c860144017800d00020e0c99e82a901de028c748836f0b2e3802077c02d000604d46c09051231a152c05683cd056e097c17e40a38146032e1b781b905d5028e0518151028a3d9a051cfdd028e3d8a03dc5e5119d01461548001001a00bc1c1814d053a0a9c001807b01460e141bc92e7019601440568dad2c2d028e30b80330bda075c8c3407b86f60532017c383267a000c15382a901de01ec2de802f01ee0dec081402f80f616f4077800d00020e0c99e82a7055203cc01793d90c86028c13e898f0d5e4dec08d40a38f96000c01691d12bf6452c051842d098a02e435b89052b4e0be404083810ead00be03d85bd001a000499e8003053a0434017914b2a4210b40098081295100be08686b701e60f3403d84870b6e16f4077800d00020e0c99e8003054e0a74154898f01e24a9c0658261005e4b9c056935b0cf6132c92488091576045c1a894aa822f012c08b8ab7167e36cc5ae410d81e60f3403d85b70b7a03bc006800107064cf415382a90146263c9af80f184d203c2051c3cd00060a748a59521002602e405182fd04be02b2079c3cd00f611e42de800d00024cf400182a7053a0aa4079802d23a2452c17895210026028c056808104aa099c22483bd251a48241a5881d00c23092079c00305520a9c03d83790b7a003414e80f30d6e04349ec864316621e42086c2a701e64b2c03d85bd053a0004006800305520de406580ad1b5a585c35b848708f20e0c99e8755025a19c43c88061235a04340258c24825b01ec2de829d0002003400182a9054e0de406580ad1b5a03ccb0b86b70cf64b2c1e6848707064cf4404870104da49241188abb021a04b408bcb43145a045c55f412d956e2cfc4188b5c821b0714a6a40f380f616f400182a9054e0de4065838301de09f41e6800d00a2098412992e726b64a341de881d0995032e040807904be585c028407b81de00340008383267a000c153829d055201ec2bc80f30102186411280cb015a1c0c6d68447208a4d5c90492490146))))) (q (q (q (ReplayFast.packedGroup 6 0xb4669a966e84c3587c056425d8c864d920c3ceef0956390a0acc7210c220b244418186820f041c1198ed1271e309a01ec03d02b105561e887c90c32140415b836304ba055413092ef1b0e133426787db06590b3e5938aab07c206d47a942c987824eea160c0092e410aee1e289fe84a3032415d4241a69e06220c3c0690e4212d20a5d3d90a06090459287eb19a6190c0a58813099600046848bd715520b04614840104a2061c63142c58b7200ea160c7eb19a6190c9ec85030482204c2658001164a34244878bd68483204c1208312829700044098d512cce052a156c73d0f2a028c05c900685530aa47c98f9d04ce3e2a154c2a9292a09c47c242a99f2209a47c442a79aae2f4214eccd71992318c57e915518ed0a660348f36826b179c09a429585223b0213ecfcf1ed20c5480e427188e633b2136c4f519d909a62338cec84cf1194676426588ea33b201dc4070075098e30584a2838318f40e0419782ea065a11ac5b9046909861b182c481bb191c06e425f8e9634f2065c0cb25ad063e1e7818e84bb0d8c16441e19aca078212bc0d305fd07b6203803e810318840f64037806e0202039d62900e502ee06580ba84ab032caeb42538666001a0d4c6470351094635280068487032cb03423187ca2e0a0e0c3ed1121066600496ae820b085439341038d5a372a078d1bb0a1a5daa06cc001055900f62d48cec800b334c0028d39077206e41a783e715c9001666981b9033200f406c8d3b28ee21844b88103101203c40028d34820706e4a3b885d106e248468d85e9000a349a06cc03d07a2334c0dc834f000e5754047cc2900020e2c5eb403d99a606e463183b3020600f469d80d9011e30a206cc007029e1e74138403d98c6334c0dc834f01b200f46934103800e20244098242800b001c32081b9069e0f4430d81050382040c68d93770cea0ccc84f80050b3216dc67688c915524b949ea8f7908423422081c0071012204c0818d3a8383001c3c68bb9265a0cf455488091a760edc168403d820a0c1c09e8199000e0b0c0e0837519a60ecc0dc86c3236200f41188aa9265a4b6c404824385a234ea118c13d22e644740128f468457519417d92a72c0a04ea112d09f0f2e1f9210cc50300f64f1c8ce80df08922e6a107cdc30bfd065e1e782f3032d081e348870d26e503365aa8a23019a2d220fcc459244e05aca90414d82da053450141f399da163484284fc83d333b437d845709f9077e2fc85f50b1216141a141dd8eaa03bc169900883af06fc669404b809607566e6849319d9073e67687031b99072e68d80c91551000e0018b768387318c0e0c35519a506f62558fd083770b5c63141b199da0c5c4aa8e608307184c25b8182835746d418e8444834b361c07e419f8c8a510c8af40238922008a0cdc1bf0079064e11b8f25094e3c9a07ec48d01fa33b20bcc42119d9054e1b4920e8297204c9c08fe70d6255741fe861b0c861cec1359375039e1ffc2ba950a828f4a0404c864509121bc430e96912cf20ca20a2c643102e132a09bc459001e004489041358bde19d2096c64100f62da2011c02319d904a67038006823703ec0b24117812a309c8ee888f0f3a218427b410b82163d92086cc631a721ddc68d41038c7e2e32063d1d700824a0204ec649013a519a01ec13d02fa031cb74402388da008c01e8ee081eb34ec69a8c9e817302e45be40f38d1659a2078cd3b1a822c92065c61b000d02e65b68777169902c663181c917ad028e6848b390e422de2006c7c9001901e603c961481031b2491c40798d4e00b481a402598c6031c012406b888256f41674051837e054a025c6fd0daa1c0a01ec02308d63be2011c46d08ea11a4771400d8f9601840104001800e0a9c000800d00460aa414e933d007a0e0a021c743076e102c45c88bb205e213c6fd8b15221e306201ec7030c861e6c6698b251552346c61495592d41003615380010e0600f401182a9053a4cf41c1800d01de0dbcae68b771c020d640214001853a00340009510808724f41db8aa880070d646694001801a1d04154829d054e4cf41c1800100a200f43218b7700060a9c14e82a90086012c6b780ad07fa46ac403403d85520a741538003267a0e0c000800d00a21d0405585010a061c0c01e8b770c86010c0358b57232901ae32180430f96094c12e806b1aa601e41fe8335100d01e61348e8280d70deca4183bd05da09f2021d4d529560984129837b06f20ef40ef945f070d00f638186e92e8e36846848b7729aa09847428e3b095a3a3a018cb410e962dea011c2a9053a0a9c001933d070600040068051004602a46f69119006203ba011c64505520a741538003267a0e0c000800d00a200f40778023035a00c61fd837903863a0a011c2a9053a0a9c001933d07060004006805100460124018837b06f20f34091936100d6095c0404031807a0a7400682a90c8a0c24011857f1c020a9c001933d0706000402890f51d2648f43cd8461009246cc6d080ef2956010c09183fb26c200c4130806a80871b1c07f83ad03860a941db8f791efe0754576909680470aa4322803d06120a7400682a70002008c37487030755008e0118001091a00f415495cd0c8a1e6c14e800d01de05dc1538003267a0e0c0008051008606bc88c80ad07360e741d083fb00f2097c0f983790d2a081a021c2a90c8a) (q (ReplayFast.packedGroup 6 0xc40eb805e818f018c00b814700be041c1e080070c8a4d942cc84cb10121404094803100022074063840323ae35a485d804501fe133cb3681770b7e280c092834519a606fc3118411117a212c0ab4125828e001c322936500c600c4265881d23ae005c0638129080642ec2808001008a35a4267966d02ee16fc501805f03ae051c003864526ca018c01884cb103a475c00b80c70252100c85d8501000201146b484cf2cda05dc2df8a0325020234092805f020e0f044048cd30252188c20888b9110e30a464f9183069e1d047bd41778b9615e40af822e80c7005c02f81070782001c32284cb1012186401882e322b2280c66981bf0c46104445d884f1bf6346a022d25f05721efc4d24017828e0854003864526ca132c28086190942017c0be812902ee00c4000941307f6389c0319119140647ec052809913aa005c02282e308660b5468d889b103a072c2fd84990e5e1f848ef82ab0f9a03dc0e1820d0c521a4c7a68aa71ea21af434d40459406191402285cb0876226c07e84992d8e456c1168e15126e070c7418ec7037e03ba0a3c129024700c406c4063855e018a02fc0070c8a05dc0a3805f0c32140426593651012008455482c90dd64ec403f93db247a0b343668269256212642d640638c8a4d941fd831b1c4e06b42e581230411017e0a3805f15520b24003806324b6558c30e8031000220740c9941b07ae422c9eb806d04ae02dca0c94eb04dd054e0a98b708327504c71384af0b95063e922830f0115051e02f80310252001c2818645061257342e18aa91406558c40e89c307f603d43de87551e2203bc00c8e0080bf001c3228129006200046f693d9046e0b8c0a38a03031e3f1484081a30b6e1874404873d0526295c53f8aab07be017a0c7ca03006204a406c8007250202646f693d91ad2475c0638001024a2aa430e925b031e43fc16681c3054a03f416a822d0e7a064c6844237846e051e0038147155108de6b491d71bda001c55491d52502026420180c70f96191492d818f2cf643fc16685cb01fa16042bb94b3100e1c44b2a41bda502026437896810b8600ec0729378832708dc0de819284d30b2437593b104d10b26003926921220294b2842c185e2090a097c375025e3b1a157c64507f644640d6812314110aae003864502ee0fec18d91191c4206b2151c6890872127a14cc02d1bad09be2e58c7b0a8a03f446d928c84d30b3407e413f9c6e04fc71c40c1806200040608bb084c73a3c734813f1cf103060608d08830f061c78041f79d1a07dc745425f9e3e3c6c1388f2080cf1704033425b84e2099c7fa412584b655a40924259a73a5082127ca7b02f229e2120ced904e23c0a0fbc2711d09078677f8f07292a3baa0e4cee9198e3bd20e0d295210906ce7428e8d04d23a1a0d2c0eb1f1d067e17980fa82b30aa4016816c82a707dc5a84151837e280a0a2d0611485046628185c32a99018e003861d0c8a02ac0548b3280bf19cc3008d8d049a054477d40318002001c02f803117b21fac0a2403180be00c4003871f055604640a2806302a62c9a031c05f000e0aac38f80310232051469e8063218a023410e4153800e1c7c02f82ab006204640a28d3d0466018c41841458062001c1b4871f00022064177815322d5046640b811880bf018c0188d090e3e001c08382330e420f0c9bf896111020b24127805f21262aa2031c063000e20248b5803106d21c7c1558001020e051408c8d3d05de054e0cf85bf0349046668487eb09724cc40a98b790e822aac300861700d20f0408c8189109a214c44388811376538c65081c904b2318a08cc7eb1a3a4cc4555811901924f2450141458e3e041c1198063101200c4684800706d21f1439086111a764cc40a984971552185c0ac81710592346c136887d210221fc693410780022f5a031c80900c6051408341a58c360b6a0cfc61b080e031494241078062342400383690e3e00045eb8b25020e349c24b908104da07020a2c03100c6280c38f83ed0fde2024684800706d20a8c0008645218a09bc1778677011a02943aa8bd70e7a180430b81450e422aa4a888298828b2aac08bc25f1a3a01a41e0918301920902031c007101245ac1b482ab054600042e185b90b7e1c0c08b8645218a0bbc1fa9049008a4ef49df80fd021a1e546c38062822f001c404916b0b7e16e42e185990062342438f800117ae2c946938d1b046605e4284811705a2327a08bd3c304b234e41318c628063001c1b4871f0546000430c814511c606cc9e580311012385c69d8b2507da1f1c0b98bd71552349ca888f95012a08cc1e08c9f11120fc41b282af022d00c600381451a7600c438f85570e3e000410e8bd68063001c30c836903664f2c0a2871f05560a8c0008645218a416c0f083f5033e0264824808d048a1c0c0228031034a0b020d9c007028a1c7c00081b3218a385c046880905ae281c10e89aa85af000438f82d7000e051469d82df05461c7c0038145218a023470b88090c6e544481e42df80020a8c155871f000e0514862808d1c2e2024018841b07ea40fc69594131f7a527c6514031967200c45c48b7a8367238c00381450e3e000416f8809036608cc5928809106234ea0d9c9ab15962f6c52181b31b650b7e00381450c320da438f800105b74ddc5eb8d27020e34ea16bc23317ad041e59281071405) (ReplayFast.packedGroup 6 0x79c11281371d2e028c6bc40b9800e280c02285c300664b7c00b8a03000e00cc02285c30b7e02c40658d710e0600c406c80070002116447d925d08ae003c05686870116079c02c94351d2e0d340e980b90565032e5018033008a00c400385c3001a16fc00086650cd6032a080d2df0197116447d8457001e02b4347868d011605d409b40b1888620b4125409d83923b6a022ca0302d600cc00b814d016e04ec0238049008a001c501814d0002187402c806501c6027438196c500463a5c055908b0e7a1e5405180b9055a096c7f6409d800e187401885030916025e1859186808b001c0b58017029a02dc09d8047009201046f8800106ba02b42818703008a52ac74b8097274e0be417080cb04360266060805f80be0a6a022c045000e00c4221904b00762d6a022c703002e00c496181b28067001c50180170062000432085b901b2011404b80330a0602ac054870302d6047c08a80b1001608ec14a85f5026a12745b480991d2e0a5c1c8903b1d5e06ac04e40b1822a047c2dc814d0e06025c91f8015016246fc05f40b18b72053406f870302b2025c9618aa901d602c46298cb919f624a458840eb959a06d45d940b180d202c471e40c78e0a161c2c581f2806700c406c80070b7219048d18309278e01ec11c87cb080205ac0a68033022a063438194b50d5a02b4245828f0b1643ca022ca03000e016495c803101b2001c2dc8641002e00040b5814d2096047c072897d052208ec0228503015657ac3818ec10bea04d424e8b6901320a5c83a903b01960be474b809d94561c0c04e8b6704bd02764bb8b5881330a34043973906fe1d42022c03101b2001c2dc814d02d6047c4be823b02f64ae407282910186412c320801700020c2433c807b025a1f2c20093d910120a5c0b482f30e7a1fec2c680bf23e201147c082172c922c5c060805f836a0a4a022c0a3145a2df49618428806705ac0a681d5016e5d0200bc045000e00cca09801700be04a40188d090c260274501809923460b8c2d8932d0a1a02a43aa8809103a06bc080878d18c604bc90080ee8133005c04e8a0300be34243098033282600c4094804500e605c4000809919ae2ec46008cbf18ee0f04034823301920624118884c813b011401980070c8a00c42dc83190a060c2204cc1bf0a4d0116019801700be00046b486f11406342402281bf17ae01a471d4045800e00cc3788a031bda468c9ec80310002031a019c01700be05f40038645025200c400080330a060b8c02283fb1c4e446450180a50132275404e93d901b21cf459880eb037e031e0638bb081d7342421592e7053210dc3c880eb004a04347a540eb86c20c0204ec0171a12017c00380451c4e280c04e81bf000203ac0878f3117ad043e0948c2881d703ac0948c2f01d600045ee809d07be03ac02f8613000e01147138a0307f64464046803305c6045a075c05f000e01147138a03013a06fc01985030c8a04a4000861b0cee30a45eb88091c250276003804507f6446404680171c4e280c01982e30a06017c32281290062000465c809d19b2186c33b8c2917ae335c404821c813b03ac3098bb318063304034809c81d71c845d94045800e00cc281805f0c8a00c40318045061203d43de85c302a23a4a022c063002e3424018812901b2001c01982e30a06017c0be86450002100c8eb8d6927b206f40228a03061e06fc215810f0891018e0188cd2806700cc6f680070c8a02a481b83fb01ea1ef400b8d0902521d54055805f00022f5c03495111e7100ce00b805f006200046848157024a280c019831b08b2018c0df8e3b00d22f3c13681a480c72ec4664806901d609b47994033802e049450181571a12017c00386450062000401992692122475c47d8391061203d43de8bd70b963a4c0348617027e06fc13780628067005c0928a0302ae342402f817d0062000418781770066355463181c30376066c78c8069176105de0929245061e055c018800d0252036400b80070c8a08b405688fb034e008c07e85cb088a185c15186e080670494922830f02ae00c40068017000e19140bb8617006619dc05688fb034e40e437096090a821e343c780fd2cd620720bbc1251406017c0be85cb0b2904960ab80310252036400b805f000e19146f096df015a049404c836d12fa57ac0ec824502c5055e018812901b2005c02f817d000e191400080a51ad2587c93481af206e0c241fd82a5031e5b7c0af92e9024a08ac1148147a44e03f2092c17d0211041e0df83590079031e02f80171a1201a430981290062300465f80c1013b08cc12840638002005c39e81290eaa00c407780c11e6d005e08380070c8a4d942cc84cb1012140430c805f025200c40008147002e018c7e2809d0b72468c50180c72502100c8eb8d6927b242ec04680ff0b02201c3a092091c3259ac2678579045e0d1466983c1025206fc311841105b222e43428c18818f001c322936500c616e450184cb101214048d1801700be041c1e08129006201cc06381bf082222ec4278dfb183240ac68f40c78252001c32284cb1012140403193650b72280c8d1801700be041c1e08171006231dc6008cbf19ae08cc30780c9043a08c4046884d27d5018e00b80070a0204a403180c727b21ef407a81251406378422c8d270eaa54440758ff8824b005c0038501018e4f643de80f51d26))) (q (ReplayFast.packedGroup 6 0x58c1ae92150159027600385bf0b32005c00095e3013a0d2455481b5162e05e429780d111e502763de88151d2622ec0db884f030a440c307814280fb013400b8a03000e00ac00880470b7e02c403e80fd04520704063866501fa07c4018881d0452038c40396030139038e07e82a1241244ba063c0fd000e16fc01880b500c2190c97d87ff07360e44368904705fa0276188809c80fb0004008873d009a005c50180070056011c2df80b1006202ac331866f00fa031c747814119723b5c722824f02f201a45d640c7802e001c05882a1000203040f6805f025206ca05ac0010e7a005c78780c100be3a5203ec0010e7a005c01887bd00c23c3c060804581ea0112026c0070056004402382a102ea187402c804d0156198c337908b1d5e0e443be803100c21d54000873d015203c47a1901509ce3fda026c00700b2005c501802b008e16fc058804d000e03f49ec807c809b280c00380470056005c2df80b101fa016402693d700fb420c086809c809b280c00380470002004400b802b0b7e02c407e88db0382088c02c815d01a602d4841807d014a0134a69407d800e00c4008881d05421d540308059005601f480a8ff709b63ffa03ec03100c220740008c9f01820ad46d2827d068e01f4b6d8ef71a1d02d6b4b80b50099011e0158a0300220a840038017006200040b5814d016e04ec00780470cf20604404961f031600840ba805901c655343218405018e4bac13c81f4818f001caa68d450c86000439e80b9193e030415a8da5068e01f47008ec6808f039c0038a03002205ac0158017029a02dc09d8047018603fc1508001021e045482595eb018e02e485080c100be045c1548643025308a40e092fb0ffe580c97892090f21045e0188061017d045601880072a2a00ec99986431a8a024a087c0e70156280c0088007029a00ac150803100020164071908b1aa21cf403080f10171039e0038a03029a030c0b580ff0056000440480e70682043c05f80c100b2038c64f81291b49043e000873d000e02ac0a680310172412c9f6803b19a5039e50180110056039a078c755006201cc055801700020ad4060829b1b4a1f1c8cb8173193e0d1c03e81fd056238045e788b9115a091c79640e78542001c3aa8017006210140398809004219b433380ab02d6053405b813b008e003c06180ff00021ef440e908b012607b482595eb07a2031c3f6853d05ca043c107836f15e2045c716830d1bd5031e13588db03d21ad411740938f7a020e07782d31e2100ae50180110542001c00b8031000219042dc816b029a047c049812d01ce186c1a093cb217e101428180f1005625443828dcb018d00ae08a811f105a031c2c680b90bf209ac97988db042608bc015957b033e020c11f81da81e3429496c845b045e1a1c135802b27e2090c0f540e7940600441508093000e16e40b5811f029a00c4000873d01ce4cb433c8503017243d49258cf300c23c3a073ca0300220a8404980010e7a35e400385b902d60534096811f0c8200c440e87cb025e185c825879b2156039c28685ff07b227e402d80a10dda03c422d814f845e1a1c0f5412f94060044018881d00021cf41508093000e16e40b5811f029a04bc0a7882d01724b640a8cefb1dae09c4780414f8002004439e8a030542024c78680070b721904281807b13f21cf476289111d6904de973847b045d04be0a6916d0b1602e4281973709161be4016821e817320b405c412d822a047c00385b90c8200c4000861d278e038cb4b80df29a63abc85f850301521cf42218083072220740e385f5010e201c2c580b88127001c2dc814d018605ac08a811f0002024c30e968f01c65a5c85f8da50182202464f8129821a01d2049c0070b720534061816b01fe005c00080930c02186c060829b0526578c02f83e1030a21348178b028127001c2dc814d018605ac07f80170062000485f8809017e0d040948093180104a6039814d018603fc0878b24822f5294796410fabc6043c55481b5030a41b440a410fabc6173c082c1310197507440a40bf802e0004060829b0526578c02f83e1082222e445d902f109e555c0d040b99dca3bec1338ed6808b1cf4749805f1e1900ce018801703c5004601980071406005c01880450b8616fc0588703017206cc0088df102c6037c0f14011808a001c50185c30e06005c01985bf016202e407e86690cde198c05581b3006203640088117017e0a1483d8805019502fe0008a030066001c02285c30b7e02e43818017016203f433781170e7a00c405f87bd00c2041408740bf8002280c0198007008a170c2df80b90e06005c05880fd0cde00c406c814f252a079c05f41178e06005c05881b30062045a092c68f0d0e09ac1124011800e170c38180170b7e02c407e86690cde198c05581b3006203640088285051220140658117832a078a065c7bd00620364144870300021cf40e980cb0e92043e05181531e19032e01880d904fe0a1400b80010422065c0f14011800e170c38180170b7e02c407e86690cde198c0548031001a0364000804d00222ddc74b8fc903ce018494a814e8023003c065826b00220e7c1d495f50e7100461038011001e127c2c940cba13e1f941cb83d125c6207a05cc007140601142e18703006200342df8033000235c405c86630cde19a422c845700121a3c343868d04d6) (q (ReplayFast.packedGroup 6 0x440058161000e16fc00b803100b24f5c1b987951b36016c01b97511e1500de0058a03000e170c2dc801102c24f5c018805906e643fc05585bf2d8a08b407e803701e2187420a83b102fa0d1400083e1081a22ec4ad8d09009e528202dc00b1406001c2dc801102c24f5c02c85bf01e205f400b80010037006c14d40378062001c40480e900c1006e684804f03de2f3a005c011000e280c01880010016016400d8503015643fc84593ed018620b439e8037045a0544060805b1aa22024063405fa4ba380c403405b80c2031a01bc03106e5006e50180070022002c02c803106e6001c30e86730c8619e4018822d03aa20749be830a8017000400b8011068a001c005801b0a06280c84088092796180430d805b006e3424015824d07ba383201bca030022002c00d80070a064f2c30d805b0002420430088090c821e6c00b803119b21f1415d87d712b225844b188e11076342453f8bb100d2342465f8a7f15fa14740c4402b859e2f6200dc0070016190400883451406005c01880010056186c1a093cb217e02ac054880900be0854150822d044e08841b680730eaa026400d8f0301de0dbcaf1840d117201bc01b8275010e3a32037cf3d036a36f201bc1732bc63dd46f3806e8037280c05080731012525404e80ef06de578c2068173117200dc00d8e811aba01be0da808714ce327c139932e806f38d47278e491c9601bc0da80371486092472a409da92a3a447738ea51c8e01bc01b8f09049203ac5214037a9921f6c98f401ba92a01cc01b82751a1203bc1b788732bc6103443388b9010e3a1c71d8e7f00de1a7400d81d11ac2352c52e4099813a028413881f704823ab404c8e4c81433a2c7588efd0132394204ec1f71ca63c0c759809984ea03bc1b78087836a295a02fc02b0016001c00880310c36005c50183731c520f44035870303c607da015c0070016190400883451406005c01880010056468c9e586790c02202402d873d0612017c116836d008e07547be8795105a4ba40b280ad01fe486c04692f9100e0f6c04397512e56103412688b9155e40bc0da819c810f3ff48088265200d017e003864100620c248d180d90e06073c02381a9105a5a3422d405b800e19e440493cb0c020d1400b800101820a6c149805f2bc6104c45c88bb205e213c088402b800e002c00883451406005c01880010e7a0034015822d06da0f647be805b01820a6c149805f07c2102c45c88bb205e213c04380c3161a0592043d1031a11016e6bc8151008e01bc02d811f08b61a1c1a680790881016e32081650b22372c4168705265a1524050805b054501be286858503f5011e7808ee5292a3bea015c031000e0034000873d0152002c0088a03002e1c0c023802b00be05446c393b52585017e00b8001013100ae1b980d9051209fc01585e50bf202dc85f40478e060dcc06c800d0c82280c023866d103a40ec02f828900de00aa02fd03b0e061cf4501805f0bf201bc14182e729aa028c747406f8a1a17e42fa88070b06161c0fd82a880bf021c83a8297072a0ea411d820e808f1c0c1b990bf0bca00ac037870305da361cb4681b31d2a492c0e9402b8c8242745b4855e801700440038a03002e00c4000802b0016011c06c809d0e7a029c6c39635001a0dcc38180b10146030402f8d5329aa0a2413f80b703a6078205bc667103a40ec40382dd216e0592058c0170062078c74740a780021cf4023801700620dcc38181510146030402f82a91ae2489c74c94d4813b280c008802b008e001c00b80310002027409c837307a211740d5409da44e115c0b2826b05820dca023c03106da0422005c001001608b4011804188b223ec130400b8062005c00580410886073a020c0070c2e011a015c011000e280c00085030056027434380a70082122a053c09d0d0e001c28180010d5a0104011409d8062005c00385030016029c224867b008f001c03d803106e602048c3400b801600246f8816512fa0dca015c0070a0600441a28a03002e0db4ad181ed008e117401540478022001c281822d00460004022c6870083117c91082608057001c33c8809002e00c410f829c8023001c5018017000200ac00885030b8605b40b5809d016e37c4245802302761ab4216800f0082086443640118056280c0088007002e00040238d71013a011402c80b12c6e053c22b40f18f2a000439e803101cf0304071d72b1e15031e64f810d00ea318a058cdf101be058a04ec01702d605340248132808b001c04e80b1018e000400b8e0301d20112063c0010e7a00c400380c11c0603a41698f0c8163001c2df8031001a000433786650cd6040204ec0070b7e00c400680010c360134337807d8cca0402026c12508ad011e0158a0300220a8400380170062000402385bf0162013403e861b013a0494063808301fa034696886fa8107186c006866301a20e441cb877d0f7a1d5404140d18c36049484f935123ca4e843c294150f7e50c43878cf3074a101416980ef1c5a0eba063c0070c3600c400685bf002e07b41e88253214202ec3c2904723ca50c4387950b01fa06cc67980ab0cc610141d283af01a206dc06381b502ba0dbc6d7817f1b25034671984091be9031e0db81b5163a0dbc6e085691c1102761508007102619bc40487d1059607b40038001002e16fc05880fd11b6090c3b9809d0186) (ReplayFast.packedGroup 6 0x74013866b0e0603f4b62844125d256f435b80ad005e00d600385bf0b7200c418881ed002e03040f18fa8805f001c2dc803127b21fb407980d9050e37da013ca030016004400d801d000e170c01780070b7216fc2e180170062110cb62844125d256f40f686b7015a36b4143828f226a03cc6fb87e7062203040e99016803b001c00e861d0b8616e46b8802702c210547018df6804f001c2e185b91ae2380c19f401d800e170c2dc80268037280c0058363000e0164008801b02d6053482580ff0242047400e8035214e001c33c880920f625f407280c30002008ca3c86d716c2095405f80b92e7a503a01ac035000d00761b1800702d60484825801d006b140caf59227027100761b1800702d604740a6897d01ca044c09080310cf203641fc82910476437c88f82968037280c0058363000e016400885c30b7e16e4af582b7002e00c438180d904160fe46b893b722ed00460058007140600c40008367006e006c02c82b7003a170c2df95eb006a004407e82230452236c01c803b103a0f4412182fb1206057419f403b800e428402340398b86190cae583fd019e59aa008c367000e16fc2e18031000202ac05486630cde19a4020803b04460044ae580388083001c334866f0cc602ac1b385bf0b8657ac01b82a1023a0574089804103b250fa020c031001a00040038041008e4284129812501761c34893403b86ce001c01b82a102c6035401d820103fe25f40bd8041008e428405d870d0e1e0172023c0310071010666e8b3115a6525ca46403b8062000411795cb27e2094c01cc061016900d600385c3006e0d9c6b880272192466c19f40278002010200ec00b00360adc00380590586280c01b8367006241049bc904f2096030c07280ff003a140c01386790bc6186c40483091b3602fc3f78035281e280c1b38215060e10b423d8137066e3c347628f011e160d6c360875b0f46229a01ac48b1d3e008a00ec007006e413c9bc922706ce412c000801d105a0dac46d80b8803b001c1b3803726f2412c82780ff003a00e441680012bc6030c15b82a1002e1c643a18aa9024e00ec08b90a1101200d486e8410807703fc00383fd06824edc05f836b10125cd4b354039905a030c15080170002001c2f1862b0c8607e43b0836b11b602e408b8011101200d6af18aa9024e104445c88bb205e213c0d09103162100760038367209633ac9bc9041056e00dc00e85e30c86009c41681f9006a0daa013c00720964de40188503230e503c1e892e7132900760039379208203941b3904b209e33ac01b8007006200742818309281e5cf401c401d800e20b40fc836b00de0d0401a401b800e280c005803706ce009c321801b2666337400e9041029a0d046a886792506366c01d850300d500760058007004e190c00d8cdd15a6280c999803706ce0a8400e81ed02ea187401f8163291a034c12c401d800e280c013800b00362b4c3d6864319ba4ccc1508031003a19a4a46923124124b8c11280e6803b001c50180270036190c99993d901e1006e003800b004e280c01b8813003600742df80f0803b001c01388131406002c01b801b0182366c1fe864306ce0a8410a8307029a01b403980ab00be2cc40239529020608a47628e451d463b5c785801d115101ce00396df01e101b60038d9b018200c43cd879501c500de2dc80768037001c0138643140607b408c80070016009c50181ed040618740ba83fd0c861f2c1b38037044659ac15f8689003600fc0b1833901a60e4c28b8eaf0bfe01b424f403f82ba507c87f401b806e001c501800b03da080c013881302fa00046cd8367002e41040a68955003602e201bc0071406002c0f682032d8a00dc820845906d500de0038a03001607b410196c50c3a009c32187cb000219bc08080fc804f280c0058367000e00c40008063007e170c2df85b9058a5b1401b80730cde207407e80271ae208ba039c0071406002c01f8063058a00c40ca8d9b00c23c3c0008a030016018c003803f0b720b140ca817d002e006a01bc0071406002c01f8063058a05f42df85c30b720d9c00b80310002088c46d8037103a018400d8f0e807f018c1b38007006241046758077029a00fc30e9697133e037c7578015072a461c054805d103a04d2037cd9b00d7030405c403592aa0a8400380170062000446d80b901825a5c01a403780d61b4ca08803680d71bec82380f3006f4a341c9919080230494068400b800e280c00883450016170c2df85b9006e01bc0358073054208b41b6807d000e005c018800127b2204c041407d800e186c00b803100fa57e4404829c80fb00c40038017000201f4337808280fb001c30d87c9000203f403e804c80e7280c008800b006e01bc03580070b72005c018837307a201cc04382d303c63a4a035c0070b7216fc0af85c3068a005c00081ed06da0f4404385f700d62c745508d03036a0a9a043c0070062575406c4073800e00043de950b252a204c39d90a080d7001c30d83d100d600041a28017029617dc59287bd2bc601cc5488a9914ea06dc0bc810a80e706d420588b9205e47345d28d57191101be501800b002200dc00385b900b6018c1a280012bc60f8455481b5081622e445d902f109e01bc37784c1239a2f446ab8d0280df06d41f0806f239a34146ab8bd280df2e9c6ab8c8a80b7005c59240379406)))) (q (q (ReplayFast.packedGroup 6 0x396a00ec0070b6e007475f401f838a422c39e401d84da342200dcb5903722af200cc2150029004e5b58a2b00262af2001cbb1197e29fc00183c100790056031808900b600240dc8011011d004e1f080508023002401880110542000a008c00900c6005c0088017164a004c0318009069e00140008c9f1a4e2f5c614911327f634ea009c063002e00240008011164a20245eb8277185100460dc8b248017001c38c80c100fe434a002c017164a00240188001000e00146698bd7193e06e400c9613076a216c817893d109e22e400181c31bf649041508d1b101230a449080610c865bd466e4009802e00c4000800700121864280800b140616fc008864327b219dc404801319a62c945eb8d1b1a7205cc1f0804f0c720ed428487c50c1a06d493f88ef2482363424a88bb0e32213c97f84d08027001c0048501140618649e58d268023001c50180090c3214049e58d271406018c00380090c3214049e5801103da005c000801305422aa469d8b2517ae06d409589c11a72055464f401380c6004400b8001155234ec6148b2518c22f5a008c0070016280c2df85c3001200c49ed881d0a02021403f823c8017280c00380090016016400882a1000e14049b2801504ba19e402d88090c56186400b80310002461c3e881550486351c07f82cb07c2006a008c0070a024d940098071014a097433c805b101218ac30c93cb002e00c400080d91a8a03849bc836d002225f40b5904101fe1ef4554801d01de0b4c7a2900109ba3fe200ed5e3036a032a00ac013000e0974280867900f6005402d880926ca18ac30c93cb002e00c400084c903aa1b3c8e286a9230e012c1e882a106da0bf46a280e102d60adc07f80930037578c0824013800e0974280805b26ca18ac01880ad0026023406c836d02d603fc048902f10c222e44b88031000e140433c880904ba00044e595e30262490200ac03101022072009c0070a023e1c05691fb26ca17cc2f886192796005c018875d013e0a2c4be816504f60f448c34011a6f20db49b3897c8017001c00486190a024f2c018800b0332004406c80130dd601fc0698291168d004e01880d90016001c28082390c32461c009801508621cbc93e4013800e186428093cb03324d942f985f10cf22d1c7c387e10025005600386190a0219e4005807b047200c48c380b301b24f2c0cc80a5002a05ac0b283732a2a006c01190a72506117cbb190768037476c8f0913d20ed0056261837301b605b2009c28105160a441d7886f017a0592008c0070012186428093cb002607b40084013800e140433c825d00624f6c40e4011854200c4003800904ba186428093cb002e0044827805680230a8401880070012097407793651a8a085430c8501000208e400593cb033255e400b80112d4a008c853804921ea08bc22f836702b6504409d82d303ba02bc7dc8f5d003e4062008c23900f619e430c822d230e05b405980da8017001c30c8501279605bc0144009802e00c400080071406002c008801b003a009c00a80130a0602a406c8009005307b40314009824205940148009005a0dac8df845b24961edc83b40298242059498b83f900520dac8df802f01f6545415e8c0508b500be1b591bf024205ac00686410c2e4cb428686a7237a4a2c3db831f103a116c3ee800f041e526c96181f6805304841fc8445105a1a24996964d25160a7c8df881d052e0e540d54013802a009c0038001005e0754014808b002600d409091a3023500d60178027000200540ea80290116014c011961f014a048c1fc9283214e0a5a017c03101b202b400a8027000e00c4000828f03aa008c017803502ca5d0c4168449006e011201ac02700620484084402f813e026c00380012346035c855963500ce0a4200ac027005e0054000961f014a00c4003867901b20fe43818035281e0484ae680370ff608d201ac70308f61ab40148fbf23c24acc04540158062001c01780d90e0602b404d828f013e00dca0780350d5a005406b8448806f48b4ae640358062001c017867901b2009c38180ad013e0a046f483f9000207b4a078435005a32f401a834119b61f1c6848c63155232fc6648c33176100d6018800107b24d2c01a402fa616001a013c0070c3a009c017908b006b00c4003930b230d00be003861d006202ac052941f2a9a059432194d3252e03641639186804f001c30e82030062009c281809703a9009e003861d02ea00c4b6281d506d602ac05491bf1d5e03641c98391072a0e6414b924b24ba003c32081df21f5007600d80110016001c50180310002170c00e80ab0cde19a406c8703004e00fc032908b1d5e43fc39e839302c24dc48bb907b03a63c3c3a480a2804f280c008801b003a009c01880070b861c0c334866f0b7216fc00b8001005e0134105402f800e16fc00087950e7a00d2013c0070b8619a433785bf2d8a56f4a438205006900760038a030b7e170c00d80110016007401f8027005e1104ade86b7252200d2017ca030022007400385b90b86051c00385c30e05009e00385b9007e07b40af815d023a16fc2e1803100021c0c01380fd036235c491480cd0d0e079474b4027800e16fc2e1844125d256f435b80ad004e001c33585b900624f643f680f307260e4406c82870675009e00385bf0b86110435b95bd00690076501800b0022006c00385bf0b86) (q (ReplayFast.packedGroup 4 0x43401083752226018478a402193623c2a00dc0111a12002409e80170062001c00d81cd16d60decb6281791ef1000e0088009027a005c0188001000e0854001910b21160dec3ca810d1d91000e10a81c50042000a00ec0110039007e0e280431486285c1c58a56803b001c00e801f276216dc2d880190012005c01881c50047000400180130043578c55481071a35007e003801d0b62002409e801f27b601fc39f86eb0f2a043407c8ec9001204f400b803106f60a84a54401f800e16c4004813d002e00c40e280f7004a396a00ec011000e16dc000801d11b6008c07e801f1d123a140a48e8c803f001c000873d0c3616dc018800d0012005c0e2801f02ea5a1a00ec01d005200b400386410c3a19dc0ba8009027a00c440e8021079e00bc00c8378805f0d849168ea105060362010c0070b6e1904014861d0cee2024010817500460074004813d00620dd46ea922d01fa4be42b98055015900b6004813d0062534400c837a8053342400480170062071400385b704da3a22013c009006200045d88cbf14fe03040bc80690192060a011cd09000e16dc2d895bd25ba5b1497490f10002008c01385791d3a56f40b38ef10492290c0bf8e88804f001c2db8009030e523c013857f005212ac13140298afe04fc71d40279c7e12ac77240238066) (ReplayFast.packedGroup 3 0x7628686171a12008400e4023a65a001a00ec4130056007445d4021aa361e3498f401faa7e001a00ec95b26fe051200cc03119a60064684801b8012005c01881c5002200045eb8aa90b5e2c9200cc0070346006400480170062071400880228027002400b8031000e16dc2d8801d0a0202ac33786690022000c00d910b003e0a840098b58803f002400b8031038a00446848001000e007c24b80c5004d006e00385b70b6200740558003002202a42808009027a005c018800100360a8401081c501ee009400f8f3b15fa02546004021800e007400885011a1219bc05585b10b6e002409e803100025b14845873d0f2a))) (q (ReplayFast.packedGroup 2 0x64439e881d0186000c28680ed0bfe00543b99083069a10b40a8836b0016116c03a800f00410056286864100f21a9c34382a3001e116c2c7858d0f6a42d2001c0030029004600980070c820044aa680ab221500460088013000e19040048017006200040e2801900c6007c011880926ca0072010c0dd193d) (q (ReplayFast.packedGroup 1 0xc8d180010031000e00385011a12000400d8062800300446318013000e1904004813d002e00c400081750c3a55349b286750a0602ac404800d2116) (ReplayFast.packedGroup 0 0x200146934001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38929 : (runProg 6 (evenMask 217) (s38929,get4 s38929 0) p38929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h39 h56 h60 h68 h72 h80 h88 h103 h120 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have good : Claims4 f s38929 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3259,Z7813,(R u1 Z3 1)⟩,⟨Z971,(R (R Z5048 u60 60) u124 124),Z971,Z971⟩,⟨(R u93 Z1594 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2329,Z6560,Z2329,Z2329⟩⟩,⟨⟨(R u72 Z289 72),Z3531,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u88 Z1177 88),(R (R Z5145 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1852,(R (R Z5669 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2496 49),(R (R (R Z6780 u4 4) u68 68) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z513,Z3722,Z513,Z513⟩,⟨Z1357,Z5266,Z1357,Z1357⟩,⟨(R u72 Z2071 72),(R (R Z5803 u56 56) u120 120),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2678 u124 124),(R (R Z6869 u4 4) u68 68),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z692,Z4912,Z692,Z692⟩,⟨(R u29 Z1470 29),Z5418,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2225,(R (R Z6018 u4 4) u68 68),Z2225,Z2225⟩,⟨(R Z2972 u60 60),(R Z7440 u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3314 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1020 88),Z5075,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1723,(R (R Z5573 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u109 Z2361 109),Z6660,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u72 Z334 72),Z3575,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5180 u60 60) u124 124),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1924,(R (R Z5703 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u49 Z2529 49),(R (R Z6800 u4 4) u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z548,Z3763,Z548,Z548⟩,⟨Z1391,Z5302,Z1391,Z1391⟩,⟨Z2150,(R (R Z5850 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2754,(R Z6940 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z747,(R (R Z4949 u60 60) u124 124),Z747,Z747⟩,⟨(R u93 Z1492 93),Z5448,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2247,Z6154,Z2247,Z2247⟩,⟨Z3018,(R Z7470 u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3385,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1091 u81 81),(R (R Z5098 u56 56) u120 120),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1759 u97 97),(R (R Z5604 u56 56) u120 120),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u109 Z2409 109),(R (R Z6723 u4 4) u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z455,Z3618,Z455,Z455⟩,⟨(R Z1304 u81 81),Z5206,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1962,(R (R Z5735 u60 60) u124 124),Z1962,Z1962⟩,⟨(R u49 Z2577 49),(R (R Z6832 u4 4) u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z568,Z3830,Z568,Z568⟩,⟨Z1411,(R (R Z5336 u56 56) u120 120),Z1411,Z1411⟩,⟨Z2176,(R (R Z5875 u4 4) u68 68),Z2176,Z2176⟩,⟨Z2787,Z7163,Z2787,Z2787⟩⟩,⟨⟨Z790,Z4978,Z790,Z790⟩,⟨(R u29 Z1508 29),Z5479,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2283,Z6278,Z2283,Z2283⟩,⟨(R Z3050 u124 124),Z7587,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨Z255,Z3465,Z255,Z255⟩,⟨(R u88 Z1134 88),Z5116,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1818,Z5642,Z1818,Z1818⟩,⟨Z2461,(R (R Z6755 u4 4) u68 68),Z2461,Z2461⟩⟩,⟨⟨Z497,Z3675,Z497,Z497⟩,⟨Z1341,Z5235,Z1341,Z1341⟩,⟨(R u39 Z1989 39),(R (R Z5758 u60 60) u124 124),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2616 113),(R (R Z6849 u4 4) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z607,Z3877,Z607,Z607⟩,⟨Z1441,Z5376,Z1441,Z1441⟩,⟨Z2199,(R (R Z5986 u4 4) u68 68),Z2199,Z2199⟩,⟨(R u49 Z2907 49),(R Z7300 u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z929,(R (R Z5008 u56 56) u120 120),Z929,Z929⟩,⟨(R u29 Z1556 29),Z5508,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2312 45),Z6412,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3199,Z7722,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3264,Z7828,(R u65 Z19 65)⟩,⟨Z982,(R (R Z5054 u60 60) u124 124),Z982,Z982⟩,⟨Z1625,Z5542,Z1625,Z1625⟩,⟨(R u45 Z2333 45),Z6586,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z293,Z3538,Z293,Z293⟩,⟨(R u88 Z1181 88),(R (R Z5154 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1861,(R (R Z5677 u60 60) u124 124),Z1861,Z1861⟩,⟨(R u113 Z2507 113),(R (R (R Z6785 u4 4) u68 68) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z522,Z3730,Z522,Z522⟩,⟨Z1362,(R (R Z5274 u60 60) u124 124),Z1362,Z1362⟩,⟨(R u45 Z2084 45),(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2682 49),(R (R Z6874 u4 4) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z696,(R (R Z4918 u60 60) u124 124),Z696,Z696⟩,⟨(R u29 Z1475 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2232,(R (R Z6024 u4 4) u68 68),Z2232,Z2232⟩,⟨Z2989,(R Z7446 u80 80),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1028 88),Z5083,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1735 u33 33),(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u109 Z2365 109),Z6680,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3582,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1937,Z5707,Z1937,Z1937⟩,⟨(R u113 Z2549 113),(R (R Z6805 u4 4) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z555,Z3769,Z555,Z555⟩,⟨Z1395,(R (R Z5309 u56 56) u120 120),Z1395,Z1395⟩,⟨Z2157,(R (R Z5858 u56 56) u120 120),Z2157,Z2157⟩,⟨Z2768,Z6986,Z2768,Z2768⟩⟩,⟨⟨(R Z771 u80 80),Z4955,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1496 93),Z5453,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2257,Z6208,Z2257,Z2257⟩,⟨(R Z3024 u60 60),(R Z7480 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3433,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z5102,Z1114,Z1114⟩,⟨(R Z1763 u97 97),(R (R Z5613 u56 56) u120 120),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u109 Z2421 109),(R (R (R Z6733 u4 4) u68 68) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z472,Z3633,Z472,Z472⟩,⟨Z1316,Z5216,Z1316,Z1316⟩,⟨Z1969,(R (R Z5739 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u49 Z2588 49),(R (R Z6836 u4 4) u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z575,Z3849,Z575,Z575⟩,⟨Z1415,Z5341,Z1415,Z1415⟩,⟨Z2180,(R (R Z5960 u4 4) u68 68),Z2180,Z2180⟩,⟨Z2805,(R Z7195 u80 80),Z2805,Z2805⟩⟩,⟨⟨Z894,(R (R Z4988 u60 60) u124 124),Z894,Z894⟩,⟨(R u93 Z1529 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2291 u124 124),(R Z6315 u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7622,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z267,Z3491,Z267,Z267⟩,⟨Z1139,(R (R Z5124 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1823,(R (R Z5650 u60 60) u124 124),Z1823,Z1823⟩,⟨Z2472,(R (R Z6759 u4 4) u68 68),Z2472,Z2472⟩⟩,⟨⟨Z501,Z3682,Z501,Z501⟩,⟨Z1345,(R (R Z5244 u60 60) u124 124),Z1345,Z1345⟩,⟨(R u39 Z1998 39),(R (R Z5776 u60 60) u124 124),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2644,(R (R Z6853 u4 4) u68 68),Z2644,Z2644⟩⟩,⟨⟨(R Z615 u68 68),Z3881,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1450,Z5397,Z1450,Z1450⟩,⟨Z2209,(R (R Z5994 u4 4) u68 68),Z2209,Z2209⟩,⟨(R u113 Z2928 113),Z7396,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5018 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1566 29),Z5519,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2316 109),Z6428,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z7753,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3280,Z7834,(R u65 Z25 65)⟩,⟨(R Z986 u81 81),Z5062,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1630 u24 24),(R (R Z5556 u60 60) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u45 Z2337 45),Z6633,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u39 Z315 39),Z3543,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1187,(R (R Z5162 u60 60) u124 124),Z1187,Z1187⟩,⟨(R Z1869 u68 68),(R (R Z5689 u56 56) u120 120),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2515 113),(R (R (R Z6789 u4 4) u68 68) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z539,Z3738,Z539,Z539⟩,⟨Z1375,(R (R Z5282 u60 60) u124 124),Z1375,Z1375⟩,⟨(R u109 Z2116 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2719 113),(R (R Z6879 u4 4) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4923,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1484 93),Z5432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2238,Z6084,Z2238,Z2238⟩,⟨(R Z2993 u124 124),(R Z7454 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3325,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1042,Z5087,Z1042,Z1042⟩,⟨Z1750,(R (R Z5585 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u45 Z2385 45),Z6709,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3593,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1946,Z5716,Z1946,Z1946⟩,⟨(R u113 Z2553 113),(R (R Z6811 u4 4) u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z559,Z3794,Z559,Z559⟩,⟨Z1402,Z5313,Z1402,Z1402⟩,⟨Z2161,Z5862,Z2161,Z2161⟩,⟨Z2778,Z6991,Z2778,Z2778⟩⟩,⟨⟨Z776,Z4965,Z776,Z776⟩,⟨Z1500,(R (R Z5460 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2269,Z6224,Z2269,Z2269⟩,⟨Z3042,Z7500,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3454,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1120,Z5106,Z1120,Z1120⟩,⟨Z1799,(R (R Z5621 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2453,(R (R Z6741 u4 4) u68 68),Z2453,Z2453⟩⟩,⟨⟨Z485,Z3642,Z485,Z485⟩,⟨Z1327,Z5221,Z1327,Z1327⟩,⟨Z1974,(R (R Z5743 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u113 Z2602 113),(R (R Z6840 u4 4) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z584,Z3855,Z584,Z584⟩,⟨Z1421,(R (R Z5360 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2185,(R (R Z5968 u4 4) u68 68),Z2185,Z2185⟩,⟨(R (R Z2834 u103 103) u120 120),Z7240,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z4998 u56 56) u120 120),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1533 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2298 45),(R Z6334 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3158,Z7689,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u72 Z277 72),Z3498,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1160,Z5132,Z1160,Z1160⟩,⟨Z1830,Z5654,Z1830,Z1830⟩,⟨Z2482,(R (R Z6766 u4 4) u68 68),Z2482,Z2482⟩⟩,⟨⟨Z505,Z3704,Z505,Z505⟩,⟨Z1349,(R (R Z5254 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u39 Z2003 39),(R (R Z5785 u56 56) u120 120),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2652 u60 60),(R (R Z6858 u4 4) u68 68),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3885,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1460,(R (R Z5405 u60 60) u124 124),Z1460,Z1460⟩,⟨Z2214,(R (R Z6002 u4 4) u68 68),Z2214,Z2214⟩,⟨Z2942,(R Z7405 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z953,Z5027,Z953,Z953⟩,⟨(R u93 Z1580 93),Z5526,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2320 109),Z6524,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3216,Z7767,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3306,Z7849,(R u1 Z40 1)⟩,⟨Z993,(R (R Z5070 u60 60) u124 124),Z993,Z993⟩,⟨(R u88 Z1647 88),(R (R Z5568 u56 56) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2357 109),Z6648,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z328 72),Z3569,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u88 Z1228 88),(R (R Z5175 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z1905 109),(R (R Z5695 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2524 49),(R (R Z6795 u4 4) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z544,Z3758,Z544,Z544⟩,⟨Z1382,Z5296,Z1382,Z1382⟩,⟨Z2136,Z5842,Z2136,Z2136⟩,⟨Z2734,Z6906,Z2734,Z2734⟩⟩,⟨⟨Z724,(R (R Z4934 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1488 93),Z5441,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨Z2997,(R Z7464 u80 80),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3335,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z5091,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1755,(R (R Z5595 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u45 Z2395 45),(R (R Z6715 u4 4) u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3614,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z5201,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1950,(R (R Z5722 u60 60) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2557 113),(R (R Z6815 u4 4) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z563,Z3811,Z563,Z563⟩,⟨Z1407,(R (R Z5323 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2170,(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),Z2170,Z2170⟩,⟨(R Z2782 u120 120),Z7032,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z783,Z4972,Z783,Z783⟩,⟨(R u29 Z1504 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2275,Z6266,Z2275,Z2275⟩,⟨(R Z3046 u124 124),Z7562,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3460,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,(R (R Z5112 u60 60) u124 124),Z1128,Z1128⟩,⟨(R (R Z1813 u97 97) u103 103),Z5636,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2457,(R (R Z6748 u4 4) u68 68),Z2457,Z2457⟩⟩,⟨⟨Z491,Z3649,Z491,Z491⟩,⟨Z1333,(R (R Z5231 u56 56) u120 120),Z1333,Z1333⟩,⟨(R u39 Z1981 39),(R (R Z5750 u60 60) u124 124),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2612 113),(R (R Z6844 u4 4) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z591 u4 4),Z3873,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1430,(R (R Z5369 u56 56) u120 120),Z1430,Z1430⟩,⟨Z2189,(R (R Z5976 u4 4) u68 68),Z2189,Z2189⟩,⟨(R Z2839 u103 103),Z7277,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z923,Z5003,Z923,Z923⟩,⟨Z1552,(R (R Z5504 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u45 Z2303 45),Z6392,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3183,Z7707,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u72 Z285 72),Z3505,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1170 u24 24),Z5139,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1846,(R (R Z5660 u60 60) u124 124),Z1846,Z1846⟩,⟨(R Z2486 u80 80),(R (R Z6774 u4 4) u68 68),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z509,Z3713,Z509,Z509⟩,⟨Z1353,Z5261,Z1353,Z1353⟩,⟨(R u39 Z2035 39),(R (R Z5798 u56 56) u120 120),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2670,(R (R Z6863 u4 4) u68 68),Z2670,Z2670⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4906,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1464 u124 124),(R (R Z5413 u56 56) u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2220,(R (R Z6010 u4 4) u68 68),Z2220,Z2220⟩,⟨(R Z2967 u60 60),(R Z7434 u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z960 u17 17),(R (R Z5043 u56 56) u120 120),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1590 93),Z5531,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2324 109),Z6544,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,Z7792,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3260,Z7814,(R u1 Z9 1)⟩,⟨Z979,(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),Z979,Z979⟩,⟨(R u93 Z1595 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2330 45),Z6562,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z290,Z3533,Z290,Z290⟩,⟨(R u88 Z1178 88),Z5146,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1855,Z5673,Z1855,Z1855⟩,⟨(R u49 Z2499 49),(R (R (R Z6782 u4 4) u68 68) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z517,Z3725,Z517,Z517⟩,⟨Z1358,Z5267,Z1358,Z1358⟩,⟨(R u72 Z2074 72),(R (R Z5804 u60 60) u124 124),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6870 u4 4) u68 68),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z693,Z4914,Z693,Z693⟩,⟨(R u29 Z1472 29),Z5419,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2229,(R (R Z6020 u4 4) u68 68),Z2229,Z2229⟩,⟨Z2978,(R Z7443 u80 80),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3315 u120 120) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1022 88),Z5077,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1729,(R (R Z5574 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u109 Z2362 109),Z6668,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3577,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5181,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1931,(R (R Z5704 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u49 Z2530 49),(R (R Z6801 u4 4) u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z550,Z3764,Z550,Z550⟩,⟨Z1392,(R (R Z5304 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2151,(R (R Z5851 u60 60) u124 124),Z2151,Z2151⟩,⟨(R Z2755 u56 56),(R Z6941 u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z748,Z4952,Z748,Z748⟩,⟨(R u93 Z1493 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2249,Z6156,Z2249,Z2249⟩,⟨(R Z3021 u60 60),(R Z7471 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R (R Z5099 u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z1760 u97 97),(R (R Z5605 u60 60) u124 124),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u109 Z2411 109),(R (R Z6725 u4 4) u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z459,Z3619,Z459,Z459⟩,⟨Z1307,Z5207,Z1307,Z1307⟩,⟨Z1963,Z5736,Z1963,Z1963⟩,⟨(R u49 Z2578 49),(R (R Z6833 u4 4) u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z569,Z3842,Z569,Z569⟩,⟨Z1412,(R (R Z5337 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2177,(R (R Z5954 u4 4) u68 68),Z2177,Z2177⟩,⟨(R u39 Z2801 39),Z7166,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z793,Z4979,Z793,Z793⟩,⟨(R u29 Z1509 29),Z5480,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2286,Z6288,Z2286,Z2286⟩,⟨Z3051,Z7608,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z256,Z3467,Z256,Z256⟩,⟨(R u88 Z1135 88),Z5118,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1819,(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),Z1819,Z1819⟩,⟨Z2466,(R (R Z6756 u4 4) u68 68),Z2466,Z2466⟩⟩,⟨⟨Z498,Z3677,Z498,Z498⟩,⟨Z1342,Z5236,Z1342,Z1342⟩,⟨(R u39 Z1990 39),(R (R Z5770 u56 56) u120 120),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2617 113),(R (R Z6850 u4 4) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3878,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1442,(R (R Z5378 u56 56) u120 120),Z1442,Z1442⟩,⟨Z2203,(R (R Z5988 u4 4) u68 68),Z2203,Z2203⟩,⟨(R u49 Z2908 49),Z7349,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z5009 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1557 29),Z5509,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2313 109),Z6420,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3202,Z7726,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3267,Z7829,(R u65 Z20 65)⟩,⟨(R Z983 u81 81),(R (R Z5055 u60 60) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1627 u24 24),Z5545,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u45 Z2334 45),Z6608,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z298,Z3539,Z298,Z298⟩,⟨(R u88 Z1182 88),Z5158,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1866 u68 68),Z5678,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2508 113),(R (R (R Z6786 u4 4) u68 68) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z531,Z3733,Z531,Z531⟩,⟨Z1368,Z5275,Z1368,Z1368⟩,⟨(R Z2107 u33 33),(R (R Z5812 u56 56) u120 120),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2708 113),(R (R Z6875 u4 4) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z714,Z4919,Z714,Z714⟩,⟨(R u29 Z1476 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2235,(R (R Z6026 u4 4) u68 68),Z2235,Z2235⟩,⟨Z2990,(R Z7447 u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,(R (R Z5084 u56 56) u120 120),Z1030,Z1030⟩,⟨(R Z1736 u33 33),(R (R Z5582 u56 56) u120 120),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2382,Z6693,Z2382,Z2382⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3585,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z5188 u56 56) u120 120),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1940,Z5708,Z1940,Z1940⟩,⟨(R u113 Z2550 113),(R (R Z6807 u4 4) u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z556,Z3773,Z556,Z556⟩,⟨Z1396,(R (R Z5310 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2158,(R (R Z5859 u56 56) u120 120),Z2158,Z2158⟩,⟨Z2769,Z6987,Z2769,Z2769⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4962 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1497 93),Z5455,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2260,Z6212,Z2260,Z2260⟩,⟨Z3037,(R Z7482 u80 80),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1116 u24 24),Z5103,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1765,(R (R Z5614 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u109 Z2424 109),(R (R Z6734 u4 4) u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z475,Z3637,Z475,Z475⟩,⟨Z1321,(R (R Z5218 u56 56) u120 120),Z1321,Z1321⟩,⟨Z1971,(R (R Z5740 u60 60) u124 124),Z1971,Z1971⟩,⟨(R u49 Z2589 49),(R (R Z6837 u4 4) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z577,Z3850,Z577,Z577⟩,⟨Z1416,Z5345,Z1416,Z1416⟩,⟨Z2182,(R (R Z5962 u4 4) u68 68),Z2182,Z2182⟩,⟨(R u39 Z2807 39),(R Z7199 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z900,Z4989,Z900,Z900⟩,⟨(R u93 Z1530 93),Z5492,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2292 u124 124),(R Z6321 u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7628,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3493,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1140,Z5126,Z1140,Z1140⟩,⟨Z1824,(R (R Z5651 u60 60) u124 124),Z1824,Z1824⟩,⟨Z2473,(R (R Z6760 u4 4) u68 68),Z2473,Z2473⟩⟩,⟨⟨Z502,Z3684,Z502,Z502⟩,⟨Z1346,Z5245,Z1346,Z1346⟩,⟨(R u39 Z1999 39),(R (R Z5780 u60 60) u124 124),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6855 u4 4) u68 68),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z3882,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1451,(R (R Z5399 u56 56) u120 120),Z1451,Z1451⟩,⟨Z2210,(R (R Z5996 u4 4) u68 68),Z2210,Z2210⟩,⟨(R u113 Z2933 113),(R Z7398 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z934 u81 81),Z5022,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1567 29),Z5520,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2317 109),Z6434,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z7759,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3293,Z7841,(R u65 Z28 65)⟩,⟨(R Z988 u81 81),Z5066,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1631 u24 24),Z5557,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u45 Z2338 45),Z6636,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z317,Z3563,Z317,Z317⟩,⟨Z1190,Z5163,Z1190,Z1190⟩,⟨(R Z1870 u68 68),(R (R Z5690 u60 60) u124 124),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z6791 u4 4) u68 68) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z541,Z3739,Z541,Z541⟩,⟨Z1376,Z5292,Z1376,Z1376⟩,⟨(R u109 Z2121 109),Z5816,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2720 113),(R (R Z6880 u4 4) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z720 u80 80),Z4924,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1485 93),Z5437,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2239,Z6086,Z2239,Z2239⟩,⟨(R Z2994 u124 124),(R Z7455 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3327,Z88,Z88⟩,⟨(R u29 Z1044 29),Z5088,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,Z5586,Z1751,Z1751⟩,⟨(R u45 Z2386 45),Z6710,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3595,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1261 29),Z5192,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1947,Z5718,Z1947,Z1947⟩,⟨(R u113 Z2554 113),(R (R Z6812 u4 4) u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z560,Z3797,Z560,Z560⟩,⟨Z1403,Z5314,Z1403,Z1403⟩,⟨Z2162,(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),Z2162,Z2162⟩,⟨Z2779,Z7001,Z2779,Z2779⟩⟩,⟨⟨Z778,Z4966,Z778,Z778⟩,⟨(R u29 Z1501 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2270,Z6252,Z2270,Z2270⟩,⟨Z3043,Z7521,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3455,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1122 88),Z5108,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1800,(R (R Z5622 u60 60) u124 124),Z1800,Z1800⟩,⟨Z2454,(R (R Z6742 u4 4) u68 68),Z2454,Z2454⟩⟩,⟨⟨Z486,Z3644,Z486,Z486⟩,⟨Z1328,Z5223,Z1328,Z1328⟩,⟨Z1975,(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),Z1975,Z1975⟩,⟨(R u113 Z2603 113),(R (R Z6841 u4 4) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z587 u4 4),Z3861,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1424,Z5362,Z1424,Z1424⟩,⟨Z2186,(R (R (R Z5970 u4 4) u68 68) u80 80),Z2186,Z2186⟩,⟨(R (R Z2836 u103 103) u120 120),Z7242,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z4999 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1534 93),Z5497,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2299 45),(R Z6348 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3169,Z7692,Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z281,Z3500,Z281,Z281⟩,⟨Z1164,(R (R Z5134 u56 56) u120 120),Z1164,Z1164⟩,⟨Z1832,Z5656,Z1832,Z1832⟩,⟨(R Z2483 u80 80),(R (R Z6768 u4 4) u68 68),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z506,Z3707,Z506,Z506⟩,⟨Z1350,(R (R Z5255 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2030,(R (R Z5786 u60 60) u124 124),Z2030,Z2030⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6859 u4 4) u68 68),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3886,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1461 u124 124),Z5407,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2217,(R (R Z6004 u4 4) u68 68),Z2217,Z2217⟩,⟨Z2946,(R Z7412 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z954,(R (R Z5038 u56 56) u120 120),Z954,Z954⟩,⟨(R u93 Z1581 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2321 109),Z6525,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3232,Z7781,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z3311 u120 120) u124 124),Z7851,(R u1 Z41 1)⟩,⟨Z998,Z5071,Z998,Z998⟩,⟨(R u88 Z1650 88),(R (R Z5569 u60 60) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2358 109),Z6649,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u72 Z329 72),Z3570,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u88 Z1229 88),Z5176,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z1906 109),Z5696,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2525 49),(R (R Z6796 u4 4) u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z545,Z3759,Z545,Z545⟩,⟨Z1383,(R (R Z5299 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2138,(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),Z2138,Z2138⟩,⟨Z2742,(R Z6936 u80 80),Z2742,Z2742⟩⟩,⟨⟨Z729,Z4937,Z729,Z729⟩,⟨(R u93 Z1489 93),Z5442,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2243,Z6138,Z2243,Z2243⟩,⟨(R Z2998 u124 124),(R Z7467 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3337,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z5093,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1756,Z5597,Z1756,Z1756⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R Z6716 u4 4) u68 68) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3615,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z5203,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1953,Z5732,Z1953,Z1953⟩,⟨(R u113 Z2558 113),(R (R Z6817 u4 4) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z564,Z3813,Z564,Z564⟩,⟨Z1408,(R (R Z5324 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2171,(R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124),Z2171,Z2171⟩,⟨(R Z2783 u120 120),(R Z7038 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z784,(R (R Z4975 u56 56) u120 120),Z784,Z784⟩,⟨(R u29 Z1505 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2277,Z6267,Z2277,Z2277⟩,⟨(R Z3047 u124 124),Z7578,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3462,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1131,Z5113,Z1131,Z1131⟩,⟨(R (R Z1814 u97 97) u103 103),Z5637,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2458,(R (R (R Z6749 u4 4) u68 68) u80 80),Z2458,Z2458⟩⟩,⟨⟨Z492,Z3671,Z492,Z492⟩,⟨Z1335,(R (R Z5232 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u39 Z1983 39),(R (R Z5751 u60 60) u124 124),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2613 113),(R (R Z6845 u4 4) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z594,Z3874,Z594,Z594⟩,⟨(R Z1437 u60 60),(R (R Z5370 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2191,(R (R Z5978 u4 4) u68 68),Z2191,Z2191⟩,⟨(R u49 Z2895 49),Z7283,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z924,Z5005,Z924,Z924⟩,⟨Z1553,(R (R Z5505 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u45 Z2304 45),Z6396,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3195,Z7711,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u72 Z286 72),Z3506,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1172 u24 24),Z5141,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1847,Z5661,Z1847,Z1847⟩,⟨(R Z2487 u80 80),(R (R Z6775 u4 4) u68 68),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z510,Z3715,Z510,Z510⟩,⟨Z1354,Z5262,Z1354,Z1354⟩,⟨Z2041,(R (R Z5799 u60 60) u124 124),Z2041,Z2041⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6864 u4 4) u68 68),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4907,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1465 u124 124),(R (R Z5414 u56 56) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2222,(R (R Z6012 u4 4) u68 68),Z2222,Z2222⟩,⟨(R Z2968 u60 60),(R Z7435 u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z962 u17 17),(R (R Z5044 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1591 93),Z5533,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2325 109),Z6548,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3242,Z7799,Z3242,Z3242⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3261,Z7816,(R u1 Z12 1)⟩,⟨Z980,(R (R Z5052 u56 56) u120 120),Z980,Z980⟩,⟨Z1604,Z5540,Z1604,Z1604⟩,⟨(R u45 Z2331 45),Z6564,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z291,Z3534,Z291,Z291⟩,⟨(R u88 Z1179 88),Z5147,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1856,Z5674,Z1856,Z1856⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R (R Z6783 u4 4) u68 68) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z518,Z3726,Z518,Z518⟩,⟨Z1359,Z5268,Z1359,Z1359⟩,⟨(R (R Z2077 u103 103) u120 120),Z5805,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6871 u4 4) u68 68),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z694,Z4915,Z694,Z694⟩,⟨(R u29 Z1473 29),Z5420,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2230,(R (R Z6021 u4 4) u68 68),Z2230,Z2230⟩,⟨Z2979,(R Z7444 u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3316 u120 120) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1024,Z5081,Z1024,Z1024⟩,⟨Z1730,Z5575,Z1730,Z1730⟩,⟨(R u109 Z2363 109),Z6672,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3578,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u88 Z1238 88),Z5182,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1934,(R (R Z5705 u60 60) u124 124),Z1934,Z1934⟩,⟨(R u49 Z2531 49),(R (R Z6802 u4 4) u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z551,Z3765,Z551,Z551⟩,⟨Z1393,(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),Z1393,Z1393⟩,⟨Z2152,Z5852,Z2152,Z2152⟩,⟨(R Z2757 u56 56),Z6982,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z750,Z4953,Z750,Z750⟩,⟨(R u93 Z1494 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2253,Z6180,Z2253,Z2253⟩,⟨(R Z3022 u60 60),(R Z7472 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1101,Z5100,Z1101,Z1101⟩,⟨(R Z1761 u97 97),Z5606,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u109 Z2412 109),(R (R Z6726 u4 4) u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z460,Z3620,Z460,Z460⟩,⟨Z1310,Z5208,Z1310,Z1310⟩,⟨Z1966,Z5737,Z1966,Z1966⟩,⟨(R u49 Z2579 49),(R (R Z6834 u4 4) u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z571,Z3843,Z571,Z571⟩,⟨Z1413,Z5339,Z1413,Z1413⟩,⟨Z2178,(R (R Z5956 u4 4) u68 68),Z2178,Z2178⟩,⟨Z2802,Z7168,Z2802,Z2802⟩⟩,⟨⟨Z796,Z4980,Z796,Z796⟩,⟨(R u29 Z1510 29),Z5488,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2289 u124 124),(R Z6295 u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7615,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z264,Z3488,Z264,Z264⟩,⟨(R u88 Z1136 88),Z5121,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1820,(R (R Z5648 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2467,(R (R Z6757 u4 4) u68 68),Z2467,Z2467⟩⟩,⟨⟨Z499,Z3679,Z499,Z499⟩,⟨Z1343,Z5241,Z1343,Z1343⟩,⟨(R u39 Z1993 39),(R (R Z5771 u60 60) u124 124),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2626,(R (R Z6851 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z3879,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1445,(R (R Z5379 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2204,(R (R Z5990 u4 4) u68 68),Z2204,Z2204⟩,⟨(R u113 Z2921 113),Z7360,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z931 u81 81),Z5010,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1564 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2314 109),Z6424,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,Z7731,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3268,Z7831,(R u65 Z21 65)⟩,⟨(R Z984 u81 81),Z5056,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1628 u24 24),(R (R Z5547 u56 56) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2335 45),Z6624,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z300,Z3540,Z300,Z300⟩,⟨(R u88 Z1183 88),Z5159,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1867 u68 68),Z5679,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2511 113),(R (R (R Z6787 u4 4) u68 68) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z534,Z3735,Z534,Z534⟩,⟨Z1369,Z5279,Z1369,Z1369⟩,⟨(R u109 Z2110 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2713 113),(R (R Z6876 u4 4) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z715,Z4920,Z715,Z715⟩,⟨(R u29 Z1477 29),Z5429,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2236,(R (R Z6028 u4 4) u68 68),Z2236,Z2236⟩,⟨Z2991,(R Z7448 u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1033 88),(R (R Z5085 u60 60) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1737 u33 33),(R (R Z5583 u56 56) u120 120),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u45 Z2383 45),Z6694,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3589,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R Z5189 u56 56) u120 120),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1943,Z5711,Z1943,Z1943⟩,⟨(R u113 Z2551 113),(R (R Z6808 u4 4) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z557,Z3774,Z557,Z557⟩,⟨Z1400,(R (R Z5311 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2159,(R (R Z5860 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2770,Z6988,Z2770,Z2770⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4963 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1498 93),Z5457,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2266 u60 60),Z6216,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3038,(R Z7485 u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3451,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1117 u24 24),Z5104,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z1770 39),Z5618,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2435,(R (R Z6738 u4 4) u68 68),Z2435,Z2435⟩⟩,⟨⟨Z478,Z3639,Z478,Z478⟩,⟨Z1322,(R (R Z5219 u60 60) u124 124),Z1322,Z1322⟩,⟨Z1972,Z5741,Z1972,Z1972⟩,⟨(R u49 Z2590 49),(R (R Z6838 u4 4) u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z578,Z3852,Z578,Z578⟩,⟨Z1418,(R (R Z5349 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2183,(R (R Z5964 u4 4) u68 68),Z2183,Z2183⟩,⟨Z2828,Z7238,Z2828,Z2828⟩⟩,⟨⟨Z901,Z4990,Z901,Z901⟩,⟨(R u93 Z1531 93),Z5493,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2293 u124 124),(R Z6323 u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7629,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),Z3495,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1146,Z5127,Z1146,Z1146⟩,⟨Z1826,Z5652,Z1826,Z1826⟩,⟨Z2475,(R (R Z6763 u4 4) u68 68),Z2475,Z2475⟩⟩,⟨⟨Z503,Z3688,Z503,Z503⟩,⟨Z1347,Z5247,Z1347,Z1347⟩,⟨(R u39 Z2001 39),(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6856 u4 4) u68 68),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z3883,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1453,(R (R Z5400 u60 60) u124 124),Z1453,Z1453⟩,⟨Z2211,(R (R Z5998 u4 4) u68 68),Z2211,Z2211⟩,⟨(R u113 Z2934 113),(R Z7400 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z936,(R (R Z5025 u56 56) u120 120),Z936,Z936⟩,⟨(R u29 Z1568 29),Z5521,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2318 109),Z6496,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z7760,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3294,Z7845,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z989,Z5067,Z989,Z989⟩,⟨(R Z1632 u24 24),Z5558,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u45 Z2339 45),Z6640,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3564,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1193,Z5172,Z1193,Z1193⟩,⟨Z1871,Z5692,Z1871,Z1871⟩,⟨Z2522,(R (R (R Z6792 u4 4) u68 68) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z542,Z3741,Z542,Z542⟩,⟨Z1380,(R (R Z5294 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u109 Z2122 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2726 113),(R (R Z6882 u4 4) u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z721 u80 80),Z4926,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2240,(R Z6109 u80 80),Z2240,Z2240⟩,⟨(R Z2995 u124 124),(R Z7460 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3328,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z5089,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,Z5587,Z1753,Z1753⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6713 u4 4) u68 68),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u1 Z415 1),Z3596,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1266 29),Z5194,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1948,Z5719,Z1948,Z1948⟩,⟨(R u113 Z2555 113),(R (R Z6813 u4 4) u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z561,Z3799,Z561,Z561⟩,⟨Z1404,Z5318,Z1404,Z1404⟩,⟨Z2164,(R (R Z5864 u56 56) u120 120),Z2164,Z2164⟩,⟨Z2780,Z7021,Z2780,Z2780⟩⟩,⟨⟨Z780,Z4967,Z780,Z780⟩,⟨(R u29 Z1502 29),Z5462,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2272,Z6256,Z2272,Z2272⟩,⟨Z3044,Z7556,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3456,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1124 88),Z5109,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1811,Z5632,Z1811,Z1811⟩,⟨Z2455,(R (R Z6743 u4 4) u68 68),Z2455,Z2455⟩⟩,⟨⟨Z488,Z3645,Z488,Z488⟩,⟨Z1329,Z5226,Z1329,Z1329⟩,⟨Z1976,(R (R Z5748 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u113 Z2604 113),(R (R Z6842 u4 4) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z588,Z3866,Z588,Z588⟩,⟨Z1425,Z5366,Z1425,Z1425⟩,⟨Z2187,(R (R (R Z5972 u4 4) u68 68) u80 80),Z2187,Z2187⟩,⟨(R (R Z2837 u103 103) u120 120),Z7244,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z908 u17 17),Z5000,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1535 93),Z5498,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2300 45),Z6352,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3181,Z7694,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z282,Z3501,Z282,Z282⟩,⟨Z1167,(R (R Z5135 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1835,Z5657,Z1835,Z1835⟩,⟨(R Z2484 u80 80),(R (R Z6770 u4 4) u68 68),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z507,Z3708,Z507,Z507⟩,⟨Z1351,Z5257,Z1351,Z1351⟩,⟨(R u39 Z2031 39),(R (R Z5787 u60 60) u124 124),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6860 u4 4) u68 68),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4904,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1462 u124 124),(R (R Z5409 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2218,(R (R Z6006 u4 4) u68 68),Z2218,Z2218⟩,⟨Z2952,(R Z7417 u80 80),Z2952,Z2952⟩⟩,⟨⟨(R Z957 u17 17),(R (R Z5039 u60 60) u124 124),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1582 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2322 109),Z6526,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3234,Z7782,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z3312 u120 120) u124 124),Z7852,(R u1 Z42 1)⟩,⟨Z1004,Z5072,Z1004,Z1004⟩,⟨(R Z1655 u80 80),Z5570,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2359 109),Z6651,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u72 Z331 72),Z3572,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5177,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u109 Z1917 109),Z5697,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2526 49),(R (R Z6798 u4 4) u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z546,Z3760,Z546,Z546⟩,⟨Z1389,(R (R Z5300 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2145,(R (R Z5848 u56 56) u120 120),Z2145,Z2145⟩,⟨Z2743,(R Z6938 u80 80),Z2743,Z2743⟩⟩,⟨⟨Z745,Z4939,Z745,Z745⟩,⟨(R u93 Z1490 93),Z5443,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2244,Z6148,Z2244,Z2244⟩,⟨Z2999,(R Z7468 u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3339,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),Z5095,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1757,Z5601,Z1757,Z1757⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6717 u4 4) u68 68),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3616,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),(R (R Z5204 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1956,Z5733,Z1956,Z1956⟩,⟨Z2575,(R (R Z6829 u4 4) u68 68),Z2575,Z2575⟩⟩,⟨⟨Z565,Z3814,Z565,Z565⟩,⟨Z1409,Z5328,Z1409,Z1409⟩,⟨Z2172,(R (R Z5871 u56 56) u120 120),Z2172,Z2172⟩,⟨(R Z2784 u120 120),(R Z7076 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z787,(R (R Z4976 u60 60) u124 124),Z787,Z787⟩,⟨(R u29 Z1506 29),Z5474,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2279,Z6268,Z2279,Z2279⟩,⟨(R Z3048 u124 124),Z7581,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨Z244,Z3463,Z244,Z244⟩,⟨(R u88 Z1132 88),Z5114,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1815 u97 97),(R (R Z5639 u56 56) u120 120),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2459,(R (R Z6753 u4 4) u68 68),Z2459,Z2459⟩⟩,⟨⟨Z495,Z3672,Z495,Z495⟩,⟨Z1336,Z5233,Z1336,Z1336⟩,⟨(R u39 Z1984 39),Z5754,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2614 113),(R (R Z6847 u4 4) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z595,Z3875,Z595,Z595⟩,⟨(R Z1439 u60 60),Z5372,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2197,(R (R Z5979 u4 4) u68 68),Z2197,Z2197⟩,⟨(R u49 Z2901 49),Z7288,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z926,Z5006,Z926,Z926⟩,⟨(R u29 Z1554 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2306 45),Z6408,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3197,Z7714,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3527,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1174,Z5142,Z1174,Z1174⟩,⟨Z1849,Z5662,Z1849,Z1849⟩,⟨(R u49 Z2490 49),(R (R Z6778 u4 4) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z511,Z3716,Z511,Z511⟩,⟨Z1355,(R (R Z5264 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2067,Z5800,Z2067,Z2067⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6865 u4 4) u68 68),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z671,Z4909,Z671,Z671⟩,⟨(R u29 Z1468 29),(R (R Z5415 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2223,(R (R Z6014 u4 4) u68 68),Z2223,Z2223⟩,⟨(R Z2969 u60 60),(R Z7436 u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z967,Z5046,Z967,Z967⟩,⟨(R u93 Z1592 93),Z5535,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2326 109),Z6552,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3244,Z7809,Z3244,Z3244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3263,Z7824,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z981,(R (R Z5053 u56 56) u120 120),Z981,Z981⟩,⟨Z1606,Z5541,Z1606,Z1606⟩,⟨(R u45 Z2332 45),Z6566,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z292,Z3536,Z292,Z292⟩,⟨(R u88 Z1180 88),(R (R Z5153 u56 56) u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1858,(R (R Z5676 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2506 113),(R (R (R Z6784 u4 4) u68 68) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z519,Z3729,Z519,Z519⟩,⟨Z1360,(R (R Z5273 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2083,Z5806,Z2083,Z2083⟩,⟨Z2681,(R (R Z6873 u4 4) u68 68),Z2681,Z2681⟩⟩,⟨⟨Z695,(R (R Z4917 u56 56) u120 120),Z695,Z695⟩,⟨(R u29 Z1474 29),Z5424,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2231,(R (R Z6022 u4 4) u68 68),Z2231,Z2231⟩,⟨Z2982,(R Z7445 u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1026 88),Z5082,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1733 u33 33),Z5576,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u109 Z2364 109),Z6673,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u72 Z383 72),Z3581,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5184 u60 60) u124 124),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1936,(R (R Z5706 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u49 Z2532 49),(R (R Z6803 u4 4) u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z554,Z3767,Z554,Z554⟩,⟨Z1394,(R (R Z5308 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2156,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),Z2156,Z2156⟩,⟨Z2759,Z6984,Z2759,Z2759⟩⟩,⟨⟨Z767,Z4954,Z767,Z767⟩,⟨(R u93 Z1495 93),Z5452,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2255,Z6192,Z2255,Z2255⟩,⟨(R Z3023 u60 60),(R Z7473 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3427,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1105,Z5101,Z1105,Z1105⟩,⟨(R Z1762 u97 97),Z5607,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u109 Z2420 109),(R (R Z6727 u4 4) u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z471,Z3632,Z471,Z471⟩,⟨Z1315,Z5210,Z1315,Z1315⟩,⟨Z1967,Z5738,Z1967,Z1967⟩,⟨(R u49 Z2586 49),(R (R Z6835 u4 4) u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z572,Z3847,Z572,Z572⟩,⟨Z1414,Z5340,Z1414,Z1414⟩,⟨Z2179,(R (R Z5958 u4 4) u68 68),Z2179,Z2179⟩,⟨(R u39 Z2804 39),(R Z7191 u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z883,(R (R Z4987 u56 56) u120 120),Z883,Z883⟩,⟨(R u93 Z1527 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2290,(R Z6298 u80 80),Z2290,Z2290⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7617,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z266,Z3489,Z266,Z266⟩,⟨(R u88 Z1137 88),(R (R Z5123 u56 56) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1821,(R (R Z5649 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2469,(R (R Z6758 u4 4) u68 68),Z2469,Z2469⟩⟩,⟨⟨Z500,Z3680,Z500,Z500⟩,⟨Z1344,(R (R Z5243 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u39 Z1996 39),(R (R Z5775 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2628,(R (R Z6852 u4 4) u68 68),Z2628,Z2628⟩⟩,⟨⟨(R Z614 u80 80),Z3880,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1447,(R (R Z5387 u60 60) u124 124),Z1447,Z1447⟩,⟨Z2205,(R (R Z5992 u4 4) u68 68),Z2205,Z2205⟩,⟨(R u113 Z2927 113),Z7379,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z5017 u56 56) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1565 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2315 109),Z6427,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,Z7739,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3274,Z7832,(R u65 Z24 65)⟩,⟨(R Z985 u81 81),Z5057,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1629,(R (R Z5555 u56 56) u120 120),Z1629,Z1629⟩,⟨(R u45 Z2336 45),Z6632,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z314,Z3542,Z314,Z314⟩,⟨(R u88 Z1184 88),(R (R Z5161 u56 56) u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1868 u68 68),Z5687,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2512 113),(R (R (R Z6788 u4 4) u68 68) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z536,Z3737,Z536,Z536⟩,⟨Z1370,(R (R Z5281 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u109 Z2115 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2714 113),(R (R Z6877 u4 4) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z718 u80 80),Z4921,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1483 29),Z5430,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2237,Z6076,Z2237,Z2237⟩,⟨Z2992,(R Z7453 u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3323,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1039 u68 68),Z5086,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1749,(R (R Z5584 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6704,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z406,Z3591,Z406,Z406⟩,⟨Z1254,(R (R Z5190 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1945,(R (R Z5714 u60 60) u124 124),Z1945,Z1945⟩,⟨(R u113 Z2552 113),(R (R Z6809 u4 4) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z558,Z3793,Z558,Z558⟩,⟨Z1401,Z5312,Z1401,Z1401⟩,⟨Z2160,(R (R Z5861 u60 60) u124 124),Z2160,Z2160⟩,⟨Z2777,Z6989,Z2777,Z2777⟩⟩,⟨⟨(R Z774 u80 80),Z4964,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1499 93),Z5458,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2268 u60 60),Z6218,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3041,Z7497,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3452,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1119 u24 24),Z5105,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1789 u33 33),Z5619,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2452,(R (R Z6739 u4 4) u68 68),Z2452,Z2452⟩⟩,⟨⟨Z483,Z3641,Z483,Z483⟩,⟨Z1323,Z5220,Z1323,Z1323⟩,⟨Z1973,Z5742,Z1973,Z1973⟩,⟨(R u49 Z2591 49),(R (R Z6839 u4 4) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z581,Z3854,Z581,Z581⟩,⟨Z1419,(R (R Z5359 u56 56) u120 120),Z1419,Z1419⟩,⟨Z2184,(R (R Z5966 u4 4) u68 68),Z2184,Z2184⟩,⟨Z2831,Z7239,Z2831,Z2831⟩⟩,⟨⟨(R Z905 u17 17),Z4991,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1532 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2297 45),(R Z6326 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7631,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),Z3496,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1148,Z5131,Z1148,Z1148⟩,⟨Z1829,Z5653,Z1829,Z1829⟩,⟨Z2478,(R (R (R Z6764 u4 4) u68 68) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z504,Z3697,Z504,Z504⟩,⟨Z1348,Z5252,Z1348,Z1348⟩,⟨(R u39 Z2002 39),(R (R Z5784 u56 56) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2651 u56 56),(R (R Z6857 u4 4) u68 68),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z618,Z3884,Z618,Z618⟩,⟨Z1456,(R (R Z5404 u56 56) u120 120),Z1456,Z1456⟩,⟨Z2212,(R (R Z6000 u4 4) u68 68),Z2212,Z2212⟩,⟨(R u113 Z2939 113),(R Z7404 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z941,(R (R Z5026 u60 60) u124 124),Z941,Z941⟩,⟨(R u29 Z1569 29),Z5525,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2319 109),Z6504,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z7764,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3300,Z7847,Z35⟩,⟨Z991,(R (R Z5069 u56 56) u120 120),Z991,Z991⟩,⟨(R u88 Z1643 88),Z5566,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2356 109),Z6644,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3566,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1200,(R (R Z5174 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5694 u56 56) u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2523 49),(R (R Z6793 u4 4) u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z543,Z3756,Z543,Z543⟩,⟨Z1381,(R (R Z5295 u60 60) u124 124),Z1381,Z1381⟩,⟨(R Z2133 u97 97),(R (R Z5840 u60 60) u124 124),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2731,Z6896,Z2731,Z2731⟩⟩,⟨⟨Z722,(R (R Z4933 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1487 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2241,(R Z6110 u80 80),Z2241,Z2241⟩,⟨(R Z2996 u124 124),(R Z7463 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3333,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z5090,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1754,Z5591,Z1754,Z1754⟩,⟨(R u45 Z2394 45),(R (R Z6714 u4 4) u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),Z5197,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1949,(R (R Z5721 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u113 Z2556 113),(R (R Z6814 u4 4) u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z562,Z3800,Z562,Z562⟩,⟨Z1406,Z5320,Z1406,Z1406⟩,⟨Z2165,(R (R Z5865 u56 56) u120 120),Z2165,Z2165⟩,⟨(R Z2781 u120 120),Z7027,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z781,Z4970,Z781,Z781⟩,⟨(R u29 Z1503 29),Z5463,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2273,Z6264,Z2273,Z2273⟩,⟨Z3045,Z7558,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3458,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1125 88),(R (R Z5111 u56 56) u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5635 u60 60) u124 124),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2456,(R (R Z6744 u4 4) u68 68),Z2456,Z2456⟩⟩,⟨⟨Z489,Z3647,Z489,Z489⟩,⟨Z1330,Z5229,Z1330,Z1330⟩,⟨(R u39 Z1978 39),(R (R Z5749 u56 56) u120 120),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2605 113),(R (R Z6843 u4 4) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z590 u4 4),Z3868,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1427,Z5368,Z1427,Z1427⟩,⟨Z2188,(R (R Z5974 u4 4) u68 68),Z2188,Z2188⟩,⟨(R (R Z2838 u103 103) u120 120),Z7246,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z920,Z5001,Z920,Z920⟩,⟨(R u93 Z1536 93),(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2302 45),Z6360,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3182,Z7702,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u72 Z284 72),Z3503,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1169 u24 24),Z5137,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1845,(R (R Z5659 u56 56) u120 120),Z1845,Z1845⟩,⟨(R Z2485 u80 80),(R (R Z6772 u4 4) u68 68),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z508,Z3710,Z508,Z508⟩,⟨Z1352,Z5259,Z1352,Z1352⟩,⟨(R u39 Z2032 39),Z5796,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2664,(R (R Z6862 u4 4) u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4905,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1463 u124 124),(R (R (R (R Z5412 u56 56) u60 60) u120 120) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2219,(R (R Z6008 u4 4) u68 68),Z2219,Z2219⟩,⟨Z2965,(R Z7422 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R Z959 u17 17),Z5041,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1583 93),Z5530,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2323 109),Z6528,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3235,Z7790,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3313 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1016 88),Z5073,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1712,Z5571,Z1712,Z1712⟩,⟨(R u109 Z2360 109),Z6656,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u72 Z332 72),Z3574,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u88 Z1232 88),(R (R Z5179 u56 56) u120 120),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2527 49),(R (R Z6799 u4 4) u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z547,Z3762,Z547,Z547⟩,⟨Z1390,Z5301,Z1390,Z1390⟩,⟨Z2146,(R (R Z5849 u56 56) u120 120),Z2146,Z2146⟩,⟨Z2751,(R Z6939 u80 80),Z2751,Z2751⟩⟩,⟨⟨Z746,Z4941,Z746,Z746⟩,⟨(R u93 Z1491 93),Z5447,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2246,Z6152,Z2246,Z2246⟩,⟨Z3011,(R Z7469 u80 80),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),Z5096,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1758,Z5602,Z1758,Z1758⟩,⟨(R u45 Z2398 45),(R (R Z6722 u4 4) u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3617,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1960,(R (R Z5734 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u49 Z2576 49),(R (R Z6831 u4 4) u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z566,Z3823,Z566,Z566⟩,⟨Z1410,Z5329,Z1410,Z1410⟩,⟨Z2174,(R (R Z5872 u60 60) u124 124),Z2174,Z2174⟩,⟨(R Z2786 u120 120),Z7157,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z789,Z4977,Z789,Z789⟩,⟨(R u29 Z1507 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2281,Z6276,Z2281,Z2281⟩,⟨(R Z3049 u124 124),Z7585,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z247,Z3464,Z247,Z247⟩,⟨(R u88 Z1133 88),Z5115,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5640 u60 60) u124 124),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2460,(R (R Z6754 u4 4) u68 68),Z2460,Z2460⟩⟩,⟨⟨Z496,Z3674,Z496,Z496⟩,⟨Z1337,Z5234,Z1337,Z1337⟩,⟨(R u39 Z1987 39),(R (R Z5757 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2615 113),(R (R Z6848 u4 4) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z601,Z3876,Z601,Z601⟩,⟨Z1440,Z5375,Z1440,Z1440⟩,⟨Z2198,(R (R Z5980 u4 4) u68 68),Z2198,Z2198⟩,⟨(R u49 Z2902 49),(R Z7296 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z927,Z5007,Z927,Z927⟩,⟨(R u29 Z1555 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2308 45),Z6410,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3198,Z7715,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u72 Z288 72),Z3528,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u88 Z1175 88),(R (R Z5144 u56 56) u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1850,(R (R Z5668 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2492 49),(R (R (R Z6779 u4 4) u68 68) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z512,Z3719,Z512,Z512⟩,⟨Z1356,(R (R Z5265 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u72 Z2069 72),Z5801,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2677 u120 120),(R (R Z6868 u4 4) u68 68),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z682,Z4910,Z682,Z682⟩,⟨(R u29 Z1469 29),(R (R Z5416 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2224,(R (R Z6016 u4 4) u68 68),Z2224,Z2224⟩,⟨(R Z2970 u60 60),(R Z7438 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z970,(R (R Z5047 u56 56) u120 120),Z970,Z970⟩,⟨(R u93 Z1593 93),Z5536,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2328 109),Z6554,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3258,Z7811,Z3258,Z3258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38929 ok38929)
