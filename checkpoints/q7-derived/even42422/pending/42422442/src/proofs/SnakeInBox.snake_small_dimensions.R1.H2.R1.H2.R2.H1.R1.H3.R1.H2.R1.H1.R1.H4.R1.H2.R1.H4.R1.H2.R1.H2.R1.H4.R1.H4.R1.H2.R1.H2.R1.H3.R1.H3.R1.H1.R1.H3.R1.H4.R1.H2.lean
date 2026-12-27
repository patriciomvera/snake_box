import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 9003074034455920082956) (lf 57349)) (node (lf 11208532105) (lf 107215269249088) (lf 11208532105) (lf 11208532105)) (node (lf 7047159881) (lf 9298023790048298139676) (lf 7047159881) (lf 7047159881)) (node (lf 7315726437) (lf 972862741193359374) (lf 7315726437) (lf 7315726437))) (node (node (lf 1188989884648439812) (lf 3359035) (lf 7305649325995941199894) (lf 1188989884648439812)) (node (lf 4362461229) (lf 1134993975837704208) (lf 4362461229) (lf 4362461229)) (node (lf 100949364644900102929465358) (lf 9371846803936382615596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 59930162339885) (lf 1044926383417786406) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1140957193) (lf 3342703) (lf 9002947957855609290808) (lf 1140957193)) (node (lf 101717107957927) (lf 1144052852273938448) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 900825483825446976) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584194641) (lf 1130537662458789992) (lf 7584194641) (lf 7584194641))) (node (node (lf 10478164980977407000588) (lf 16913031292) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 698140414741495816) (lf 6241755165) (lf 6241755165)) (node (lf 7986815065) (lf 9076689871766028861448) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1335435) (lf 3211535) (lf 9002749776382260445198) (lf 1335435)) (node (lf 3154485291) (lf 112163272900684) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 9298167905236374257692) (lf 128107668906121) (lf 128107668906121)) (node (lf 1099008067021611172) (lf 936833944576983060) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1155085) (lf 3227975) (lf 9076545771971115532324) (lf 1155085)) (node (lf 3691421747) (lf 95662746484752) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192721) (lf 7379517380278345973806) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091597) (lf 1044936279022436408) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46731190509587) (lf 3408255) (lf 9076843028238220197958) (lf 46731190509587)) (node (lf 35737953558581) (lf 94568603549726) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 9371954901322555981888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896691) (lf 7969624018563054534664) (lf 16577896691) (lf 16577896691))) (node (node (lf 12819095703) (lf 774708756708950046) (lf 12819095703) (lf 12819095703)) (node (lf 17114325167) (lf 138551351017536) (lf 17114325167) (lf 17114325167)) (node (lf 8523620447) (lf 1062934733338279944) (lf 8523620447) (lf 8523620447)) (node (lf 1007731) (lf 8781713103371979554824) (lf 1007731) (lf 1007731)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 8781587005880947834894) (lf 9463472261)) (node (lf 90673421238057828838834188) (lf 1144046259834699888) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996941) (lf 864777995108745246) (lf 5167996941) (lf 5167996941)) (node (lf 16577847527) (lf 1044920335768289302) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 3539285) (lf 8560262117887677497380) (lf 112711552966797)) (node (lf 64324987297813) (lf 1080963973643681808) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 9371846805035894243374) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574767) (lf 1062958374113345606) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087519248530) (lf 109964249595920) (lf 9003074076237361938520) (lf 954862087519248530)) (node (lf 1548459) (lf 105564659515436) (lf 1548459) (lf 1548459)) (node (lf 119311374647496) (lf 9372081006510169096264) (lf 119311374647496) (lf 119311374647496)) (node (lf 134706483601589) (lf 7969660047360073564168) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1351843) (lf 107213927071788) (lf 1351843) (lf 1351843)) (node (lf 1459221260487163908) (lf 139651667968076) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 6510288977) (lf 828747552983023628) (lf 6510288977) (lf 6510288977)) (node (lf 115457101795695841518534718) (lf 8559964867118130970636) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 9002749779680795328532) (lf 4765048839)) (node (lf 7449468967) (lf 16107044880) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132620) (lf 7527055302971760164908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080992019110461640) (lf 1130517866685792292) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 81605370723237347941498886) (lf 3195235) (lf 7969930279830390702118) (lf 81605370723237347941498886)) (node (lf 9002857885867424759972) (lf 112155421147152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 8265060178308352278580) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372026984762366017710) (lf 1130537660848177232) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782210711) (lf 11544059948) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 116559910174766) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 9371954913417183887446) (lf 1826971) (lf 1826971)) (node (lf 140204310421719) (lf 7674593206973476683784) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229502117) (lf 1080971124630487086) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 131956428636256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 1130537656284774412) (lf 1892581) (lf 1892581)) (node (lf 8523620417) (lf 9002839847275296391180) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 9002677718788222386190) (lf 155659)) (node (lf 15637733513) (lf 1135014321366990912) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852041) (lf 8265060165114212745244) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852630117) (lf 1062934733740933134) (lf 7852630117) (lf 7852630117))) (node (node (lf 13490004101) (lf 3506491) (lf 7674593214670058078230) (lf 13490004101)) (node (lf 7583834159) (lf 819749693805658128) (lf 7583834159) (lf 7583834159)) (node (lf 53331750412365) (lf 963864884029276204) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016382146554406048989228) (lf 1071947981182058534) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10035389073414974177288) (lf 3252619) (lf 7969930297422576746566) (lf 10035389073414974177288)) (node (lf 101717107859607) (lf 98966515908636) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 918839882334961728) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192107241) (lf 1130534364192292972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537312397) (lf 878296495806578716) (lf 10537312397) (lf 10537312397)) (node (lf 8523341879) (lf 117659958689846) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 747682759421771784) (lf 16980386013) (lf 16980386013)) (node (lf 958553) (lf 8781587002582412951560) (lf 958553) (lf 958553)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 7305739393590442262542) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 131954482479182) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258696) (lf 7527046288075924013086) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7047274567) (lf 1071941933398343700) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143965709) (lf 3391821) (lf 7674737337554715590692) (lf 42333143965709)) (node (lf 16308936883) (lf 1135002771930857488) (lf 16308936883) (lf 16308936883)) (node (lf 101553901350691461164236816) (lf 9297978763947629002798) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104127590573) (lf 1071957876786708536) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182836931262867980292) (lf 1335312) (lf 8707836094666878156880) (lf 10182836931262867980292)) (node (lf 1405158271937331252) (lf 109961766567966) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 5973401685) (lf 918844280381472840) (lf 5973401685) (lf 5973401685)) (node (lf 16577880243) (lf 5534662808028219293704) (lf 16577880243) (lf 16577880243))) (node (node (lf 12953313437) (lf 918841536971112478) (lf 12953313437) (lf 12953313437)) (node (lf 532541) (lf 116561655005256) (lf 532541) (lf 532541)) (node (lf 6376054815) (lf 1098963530357309448) (lf 6376054815) (lf 6376054815)) (node (lf 2056435) (lf 5534662810227242549260) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3195173) (lf 8707836058382994440206) (lf 11074117765)) (node (lf 130304812884133) (lf 10603446288) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 9298077834343338311710) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 1071941933532561430) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453707914) (lf 3359067) (lf 8781695104366632828964) (lf 918828892453707914)) (node (lf 93091568025198314593222676) (lf 1008911876090232848) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 1135002771931119662) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332567834670) (lf 1098987171132375110) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1237015) (lf 13086867472) (lf 9076897092324469669996) (lf 1237015)) (node (lf 1564843) (lf 116559775957036) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 8265096220299510841420) (lf 761939) (lf 761939)) (node (lf 134705544077493) (lf 7305586267904576503816) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1351717) (lf 1135014320024813612) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 16107044942) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321425) (lf 936833944040112140) (lf 15101321425) (lf 15101321425)) (node (lf 1148555360443547838) (lf 7969732107153134878732) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355786375) (lf 3244337) (lf 7969930269934786052116) (lf 13355786375)) (node (lf 91277957943849737030778894) (lf 783712100156669968) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784583) (lf 7527082324569524437036) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040960235) (lf 1130533259848810532) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3178857) (lf 8707836071577133973542) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 1144026463994478608) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364884) (lf 9298167918430513791028) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1144045712696983726) (lf 1130531064315183192) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870385950048390) (lf 12886237248) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 138550143057966) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 9372081019704308629600) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 7305739390291907379208) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10846928735012479320070) (lf 1144021519413788718) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5973286983) (lf 139654083887216) (lf 5973286983) (lf 5973286983)) (node (lf 1876131) (lf 1130485979371716622) (lf 1876131) (lf 1876131)) (node (lf 8389533793) (lf 8707754992490189996044) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 9076473702282449567758) (lf 1204357)) (node (lf 15637880969) (lf 918844288233209928) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035271) (lf 1008892084881047580) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 1130537656418992142) (lf 7852564517) (lf 7852564517))) (node (node (lf 80396297311661228071944203) (lf 3178821) (lf 9076861016248450646038) (lf 80396297311661228071944203)) (node (lf 7583670289) (lf 94563234840592) (lf 7583670289) (lf 7583670289)) (node (lf 44535523123217) (lf 8855401020266358947884) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057873101) (lf 1107976778201088038) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10134659219) (lf 3219847) (lf 9002947965552190685254) (lf 10134659219)) (node (lf 135801968320663) (lf 112160655638556) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1080969471202017344) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587536) (lf 1108015261108060268) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8117414155484147122316) (lf 918841536836894748) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 139650191573046) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 891797947497889800) (lf 14832803997) (lf 14832803997)) (node (lf 7852466233) (lf 8707836055084459556872) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 9002839848374808018958) (lf 2483101701)) (node (lf 3020251173) (lf 1135023665269669972) (lf 3020251173) (lf 3020251173)) (node (lf 5302231115) (lf 7379481342685233922078) (lf 5302231115) (lf 5302231115)) (node (lf 7986798663) (lf 1130494776001740822) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000833945388945089052676) (lf 3408207) (lf 8781541981979301953572) (lf 81000833945388945089052676)) (node (lf 8929043885775664726162) (lf 918833285130780688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353737) (lf 8855301942174068244526) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167084) (lf 1107986673805738040) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108525670547) (lf 107213926793232) (lf 8781695128555888640080) (lf 117108525670547)) (node (lf 12953526453) (lf 117658348077086) (lf 12953526453) (lf 12953526453)) (node (lf 6510288981) (lf 1144024264971239496) (lf 6510288981) (lf 6510288981)) (node (lf 7852679253) (lf 7969633025762309292040) (lf 7852679253) (lf 7852679253))) (node (node (lf 12886196380) (lf 783720904101576748) (lf 12886196380) (lf 12886196380)) (node (lf 106115624304824) (lf 138551887888456) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321431) (lf 698136016963354636) (lf 15101321431) (lf 15101321431)) (node (lf 114852565098911132447113276) (lf 7674485122781442850828) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 8781695092272004923406) (lf 1543577607)) (node (lf 1062944631225090188) (lf 12214255632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 1134993975838097438) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960349040712) (lf 1130538756467507222) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 43431850270731) (lf 3490139) (lf 9076861023945032040484) (lf 43431850270731)) (node (lf 103916265447589) (lf 918844280247222288) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385237) (lf 9371954891426951331886) (lf 5973385237) (lf 5973385237)) (node (lf 140203907735787) (lf 972891879123910736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447049751) (lf 131948911812624) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 138550008840236) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 1080981565829988430) (lf 1827037) (lf 1827037)) (node (lf 1103514964915290292) (lf 7305649318299359805448) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88255274414894044026257412) (lf 900815587817930787) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664488512367419398) (lf 123159530176596) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15101272273) (lf 1044920335097200652) (lf 15101272273) (lf 15101272273)) (node (lf 8523849841) (lf 7305658327697637818380) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 8560262109091584475156) (lf 11208417415)) (node (lf 105015105872015) (lf 85767141687312) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 8264961094718503436332) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 828753601303609382) (lf 16040943787) (lf 16040943787))) (node (node (lf 95668115988614) (lf 3539307) (lf 7969885253729721565240) (lf 95668115988614)) (node (lf 65424767508503) (lf 138546787237904) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 8855337975369133785142) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211049) (lf 1130537661385048152) (lf 7584211049) (lf 7584211049))) (node (node (lf 237595) (lf 13691805772) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 109963242962996) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 127553751703656) (lf 6510321749) (lf 6510321749)) (node (lf 1144050111280234678) (lf 9002839845076273135624) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88859811120685952352403462) (lf 1135014320561684532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 7379472334386467536924) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892515) (lf 747682759824424974) (lf 1892515) (lf 1892515)) (node (lf 925761) (lf 8707800028486463782924) (lf 925761) (lf 925761))))) (node (node (node (node (lf 1204359) (lf 3457291) (lf 7674584203072756809742) (lf 1204359)) (node (lf 1044936279761125512) (lf 1008916280780783688) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595147913) (lf 8265096193911231774748) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 747682760227078164) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3293509) (lf 7674593222366639472676) (lf 11476787339)) (node (lf 1369155862459154448) (lf 819750793317302288) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 62128917192781) (lf 9372080991117006307372) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900154029) (lf 936849887965347896) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161207443) (lf 3506557) (lf 8781623065464292442182) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 123155772080156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 9298113881832055013440) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507124957392) (lf 1108016360619688046) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10551960982613777399830) (lf 1134996726765027356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 116561118134336) (lf 12819292335) (lf 12819292335)) (node (lf 9298167940976408625308) (lf 972862740790706184) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 7047159865) (lf 8707908112678497615880) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 106501) (lf 3490077) (lf 9076689875064563744782) (lf 106501)) (node (lf 7315234853) (lf 1144037461594194016) (lf 7315234853) (lf 7315234853)) (node (lf 13758980235) (lf 9297942726354516951070) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 936833944711200790) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3244369) (lf 8707800041680603316260) (lf 112711552835723)) (node (lf 64324987412517) (lf 864791188308672528) (lf 64324987412517) (lf 64324987412517)) (node (lf 131956429430984) (lf 7822320302841473335342) (lf 131956429430984) (lf 131956429430984)) (node (lf 9298240007367613317292) (lf 972886381565771846) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136348821) (lf 105564055535632) (lf 9003074071839315427408) (lf 117110136348821)) (node (lf 417835) (lf 139648580960286) (lf 417835) (lf 417835)) (node (lf 119311441764553) (lf 9298167929425630068808) (lf 119311441764553) (lf 119311441764553)) (node (lf 7852433461) (lf 6051198663690790535176) (lf 7852433461) (lf 7852433461))) (node (node (lf 15033958558) (lf 900827139401121836) (lf 15033958558) (lf 15033958558)) (node (lf 5704884297) (lf 117661435084876) (lf 5704884297) (lf 5704884297)) (node (lf 14967038111) (lf 738675560435449868) (lf 14967038111) (lf 14967038111)) (node (lf 1139548160517701820) (lf 7305577262904345001996) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 7674584206371291693076) (lf 2617368583)) (node (lf 1433647) (lf 638992) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 9372026940224896368670) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388489) (lf 1130512369127571492) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603750411) (lf 3408225) (lf 7969885243834116915238) (lf 25840603750411)) (node (lf 134702591025317) (lf 1008916274136809488) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771155) (lf 9298023803242437673012) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203907735727) (lf 1130533262801600592) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488019) (lf 138551552344080) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 105564793733166) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 1144052852273938510) (lf 1810587) (lf 1810587)) (node (lf 8523800631) (lf 8781388844198808289288) (lf 8523800631) (lf 8523800631))) (node (node (lf 12148056197) (lf 918841538044854318) (lf 12148056197) (lf 12148056197)) (node (lf 127008023044231) (lf 123159664394326) (lf 127008023044231) (lf 127008023044231)) (node (lf 827427) (lf 1062934733606715404) (lf 827427) (lf 827427)) (node (lf 1040481) (lf 7305739392490930634764) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1122313) (lf 3424567) (lf 9003074038853966594068) (lf 1122313)) (node (lf 1071952929991475342) (lf 864777994168942608) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028197523471) (lf 7527172396562072010796) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 936839992360697894) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361898509) (lf 3309933) (lf 9076689898154307928120) (lf 44531361898509)) (node (lf 93696104730989123407855654) (lf 1080981565829988368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 1008906378532208694) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584194665) (lf 1130533264412213352) (lf 7584194665) (lf 7584194665))) (node (node (lf 1269907) (lf 16107044899) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 131953475846196) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 698134917183275016) (lf 6241820749) (lf 6241820749)) (node (lf 974965) (lf 8560181037701221892104) (lf 974965) (lf 974965))) (node (node (lf 15503646887) (lf 963877534855512118) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 9371756723147742019612) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 891797947900542990) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 8707908114877520871436) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 9076861010750892507148) (lf 90117)) (node (lf 15637733541) (lf 1008911880586788928) (lf 15637733541) (lf 15637733541)) (node (lf 5973286921) (lf 9371810766343270563868) (lf 5973286921) (lf 5973286921)) (node (lf 7852597349) (lf 1130522263255973902) (lf 7852597349) (lf 7852597349))) (node (node (lf 1188989885118226438) (lf 3391803) (lf 7674584207470803320854) (lf 1188989885118226438)) (node (lf 3154485265) (lf 1144001175226662928) (lf 3154485265) (lf 3154485265)) (node (lf 100949364644900102929432590) (lf 7822338316140471222316) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 1130531060959739942) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361882121) (lf 3482023) (lf 9076734934150581715000) (lf 44531361882121)) (node (lf 135802102669491) (lf 86871887822876) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 8855337980866691924032) (lf 119311441748167) (lf 119311441748167)) (node (lf 925801) (lf 1108013062084804712) (lf 925801) (lf 925801))) (node (node (lf 10478164998020038606868) (lf 17046986878) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 112162400469046) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 1130485978969063432) (lf 8389369885) (lf 8389369885)) (node (lf 7986815033) (lf 7969930263337716285448) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1597579) (lf 3244303) (lf 9076536752677232869390) (lf 1597579)) (node (lf 11745468587) (lf 1080976073842098252) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874766045382) (lf 9371954881531346681884) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1892455) (lf 1044920335634071572) (lf 1892455) (lf 1892455))) (node (node (lf 15944059559947) (lf 3260743) (lf 7305739405685070168100) (lf 15944059559947)) (node (lf 7717953587) (lf 963865983540641808) (lf 7717953587) (lf 7717953587)) (node (lf 101553901283135817486237712) (lf 7896026214343152943150) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104396091565) (lf 1130531062167699512) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801122323) (lf 3473791) (lf 9003074066341757288518) (lf 46732801122323)) (node (lf 3825655861) (lf 95668115193886) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 9298239982621621616704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662547) (lf 8559919828922833928200) (lf 16443662547) (lf 16443662547))) (node (node (lf 12819095695) (lf 878296495940796446) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 139650862661696) (lf 17114325151) (lf 17114325151)) (node (lf 6510338079) (lf 1130533257969762312) (lf 6510338079) (lf 6510338079)) (node (lf 1007723) (lf 9003074032256896827400) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 9002947934765865107470) (lf 10000343173)) (node (lf 95119232770189) (lf 1144052854756982908) (lf 95119232770189) (lf 95119232770189)) (node (lf 6241787981) (lf 8855301933377975222302) (lf 6241787981) (lf 6241787981)) (node (lf 16040911047) (lf 1130531059885998102) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907278172292) (lf 3359063) (lf 8707836070477622345764) (lf 774704907278172292)) (node (lf 93089501971846011145191444) (lf 1144014369366392848) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 8855355985369596788782) (lf 16309215443) (lf 16309215443)) (node (lf 62129856700463) (lf 1130533262130511942) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 954862087049461892) (lf 112155286593552) (lf 9076861052532334362712) (lf 954862087049461892)) (node (lf 1548443) (lf 109962706092076) (lf 1548443) (lf 1548443)) (node (lf 123159866687688) (lf 1080976068271784012) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104664461525) (lf 8707529810309797806088) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1368227) (lf 1080958479508570156) (lf 1368227) (lf 1368227)) (node (lf 1459221260487196676) (lf 14227767374) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 12986944728738600517712) (lf 1130504670935449612) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310388959) (lf 6789140486433576091660) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 9002839851673342902292) (lf 9597689991)) (node (lf 4228243471) (lf 16912449552) (lf 4228243471) (lf 4228243471)) (node (lf 1062970472097464460) (lf 7822203208151649861676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1925227) (lf 972867689868099620) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590043142) (lf 3309923) (lf 8707800042780114944038) (lf 81605370723245044590043142)) (node (lf 9002857885867424759956) (lf 954875276826345488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854716114) (lf 1008905279020580916) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1080995317913796782) (lf 1107999867945271376) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 819742003734659206) (lf 11678277678) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074909) (lf 117659421818926) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 9372026971011221946454) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 7969741112153366380552) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526040113556504708) (lf 1135002774548742190) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 138553498501216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925349) (lf 1107970729880502284) (lf 1925349) (lf 1925349)) (node (lf 1024113) (lf 7674737324360576057356) (lf 1024113) (lf 1024113))))) (node (node (node (node (lf 9518673074317735018500) (lf 3178761) (lf 6051207674188580175886) (lf 9518673074317735018500)) (node (lf 12416491657) (lf 1144019869408149568) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874249) (lf 8855355975473992138780) (lf 57729796874249) (lf 57729796874249)) (node (lf 893029) (lf 1071941932995690510) (lf 893029) (lf 893029))) (node (node (lf 109960357789828) (lf 3522875) (lf 8707800033984021921814) (lf 109960357789828)) (node (lf 7583686673) (lf 864785690750451728) (lf 7583686673) (lf 7583686673)) (node (lf 62127843434573) (lf 1008900880974069804) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623630434348) (lf 1130534359494672422) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1204243) (lf 3424633) (lf 8560226107782356140102) (lf 1204243)) (node (lf 135802102669479) (lf 100066027552796) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653084887) (lf 7822338327135587500096) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192107217) (lf 1099008061853302892) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12684861581) (lf 783715955829489692) (lf 12684861581) (lf 12684861581)) (node (lf 4228243487) (lf 123157516910646) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 1130494775062216712) (lf 15101304989) (lf 15101304989)) (node (lf 958521) (lf 9002947931467330224136) (lf 958521) (lf 958521)))) (node (node (node (lf 1089541) (lf 3277077) (lf 7674674275065304383502) (lf 1089541)) (node (lf 15772016811) (lf 138551552344142) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443769480) (lf 7895981169550786134046) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 1098963531162615828) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3457357) (lf 7969885242734605287460) (lf 42334217707533)) (node (lf 12282388627) (lf 1144009971319816208) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 9371765740242601426990) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307497500845) (lf 1130534360702631992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182981046450943836164) (lf 1597456) (lf 8781623070961850581072) (lf 10182981046450943836164)) (node (lf 106115288719541) (lf 112160789856286) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348809) (lf 7822338331533634011208) (lf 53332287348809) (lf 53332287348809)) (node (lf 16309182643) (lf 6789041405042750504968) (lf 16309182643) (lf 16309182643))) (node (node (lf 15100797085) (lf 107212987547678) (lf 15100797085) (lf 15100797085)) (node (lf 532537) (lf 117661166649416) (lf 532537) (lf 532537)) (node (lf 8523604047) (lf 1130537656016338952) (lf 8523604047) (lf 8523604047)) (node (lf 2056427) (lf 6051171644292049518604) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 9002983963562884136974) (lf 11074183301)) (node (lf 130303739076749) (lf 11543085072) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315496973) (lf 963857187447881758) (lf 7315496973) (lf 7315496973)) (node (lf 15503777959) (lf 1130534358420930582) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980775231620) (lf 3391835) (lf 9003056033251550101540) (lf 7527046286980775231620)) (node (lf 101716973740197) (lf 1080969471201902608) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385299) (lf 8265096203806836424750) (lf 5973385299) (lf 5973385299)) (node (lf 110620845065368920025317422) (lf 1130537660177088582) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 30238650327059) (lf 116561319460880) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564827) (lf 117659287601196) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 8855446073854818779212) (lf 761931) (lf 761931)) (node (lf 1135041812513980628) (lf 7674521149379438624776) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10773132750418740527108) (lf 1144008874291871788) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 47833655336967) (lf 16912449614) (lf 47833655336967) (lf 47833655336967)) (node (lf 123709890961617) (lf 1130517865075179532) (lf 123709890961617) (lf 123709890961617)) (node (lf 1148555359906676926) (lf 8560027917512914272268) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10134610055) (lf 3309873) (lf 8560226080294565445652) (lf 10134610055)) (node (lf 96218744414351) (lf 864776894657298448) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806791) (lf 7822230229749414133804) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 1071946881670430756) (lf 15906726091) (lf 15906726091))) (node (node (lf 86871016292486) (lf 3211625) (lf 9002983976757023670310) (lf 86871016292486)) (node (lf 1499191) (lf 116553870327824) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716052) (lf 9371954894725486215220) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1974385) (lf 1062968269717995608) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851398) (lf 13087801408) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107741) (lf 139649654702126) (lf 8389107741) (lf 8389107741)) (node (lf 1663131) (lf 85221547401228) (lf 1663131) (lf 1663131)) (node (lf 140204310192311) (lf 7674674271766769500168) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10847144912193109418018) (lf 918841538447507508) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047028807) (lf 139654889193596) (lf 7047028807) (lf 7047028807)) (node (lf 1925351) (lf 738668406630473742) (lf 1925351) (lf 1925351)) (node (lf 8389533761) (lf 9002902897670079692812) (lf 8389533761) (lf 8389533761))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 6125057700878335901710) (lf 1335429)) (node (lf 101166211170440) (lf 109962102161480) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912455614601) (lf 1080949679992717340) (lf 114912455614601) (lf 114912455614601)) (node (lf 827429) (lf 1107970730014720014) (lf 827429) (lf 827429))) (node (node (lf 9597722763) (lf 3195205) (lf 9076897045045469675542) (lf 9597722763)) (node (lf 7583834129) (lf 954857684640038928) (lf 7583834129) (lf 7583834129)) (node (lf 62128917192783) (lf 9371954890327439704108) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 1130538757541249062) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013707411) (lf 3391869) (lf 9076734941847163109446) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 10469621788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1135012667535769664) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990184) (lf 1108015258960576620) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1302559) (lf 954870333855924252) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 109964048269376) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 1130512367248523272) (lf 16980353229) (lf 16980353229)) (node (lf 860249) (lf 8781623031379431981064) (lf 860249) (lf 860249)))) (node (node (node (lf 73733) (lf 3391773) (lf 7674737325460087685134) (lf 73733)) (node (lf 7315234859) (lf 1135023667417153620) (lf 7315234859) (lf 7315234859)) (node (lf 7181295691) (lf 7895990176750040891422) (lf 7181295691) (lf 7181295691)) (node (lf 7986798631) (lf 1130504671606538262) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 9002902910864219226148) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 98961281417232) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 9298023799943902789678) (lf 123159329734856) (lf 123159329734856)) (node (lf 8855504637150434525356) (lf 1130538758749208632) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283283) (lf 95660598910992) (lf 9003056057440805912656) (lf 117110136283283)) (node (lf 105565532897460) (lf 123155906297886) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973385289) (lf 8855392028460266979400) (lf 5973385289) (lf 5973385289)) (node (lf 64329148440629) (lf 8707502788712033533960) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 15033680028) (lf 878297596391964716) (lf 15033680028) (lf 15033680028)) (node (lf 1630403) (lf 139651399532616) (lf 1630403) (lf 1630403)) (node (lf 17114603743) (lf 698139315498287116) (lf 17114603743) (lf 17114603743)) (node (lf 1139548161054703836) (lf 7969633027961332547596) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 8781713106670514438158) (lf 2617319431)) (node (lf 1062952877763674252) (lf 12885426192) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871693) (lf 9298113863140357341214) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404873) (lf 747687708499165220) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25840603766799) (lf 3539291) (lf 7305739406784581795878) (lf 25840603766799)) (node (lf 103916265447573) (lf 109956397858832) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241820693) (lf 9298239972726016966702) (lf 6241820693) (lf 6241820693)) (node (lf 132507192090799) (lf 1044949473161969744) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256632915856606773254) (lf 131952334995472) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056371) (lf 139649520484396) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 1144031961552699470) (lf 1810643) (lf 1810643)) (node (lf 1135041811574325428) (lf 7674584199774221926408) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12148121765) (lf 900815593925050414) (lf 12148121765) (lf 12148121765)) (node (lf 12027736546106405347334) (lf 131955623329876) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1013431976714764496) (lf 1044912087619141644) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8523849825) (lf 7969741114352389636108) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13355901063) (lf 3522869) (lf 8707836061681529323540) (lf 13355901063)) (node (lf 131403384938639) (lf 954848888546885648) (lf 131403384938639) (lf 131403384938639)) (node (lf 43435743043599) (lf 7379562415175108132908) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 1130504672680280102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783713206178758790) (lf 3178861) (lf 8560181064089500958776) (lf 783713206178758790)) (node (lf 30239992635415) (lf 139646433083408) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 9298059833138968330294) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211049) (lf 1108004265991782488) (lf 7584211049) (lf 7584211049))) (node (node (lf 253979) (lf 1597518) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 112162266251316) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 129752774959212) (lf 6510321741) (lf 6510321741)) (node (lf 1112522164304265398) (lf 9076626821371245559816) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12282355879) (lf 1144013272338382900) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 7527046286976412385308) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 1130494775464869902) (lf 1990891) (lf 1990891)) (node (lf 794689) (lf 9076734909961325903884) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 7969732108252646506510) (lf 1335431)) (node (lf 127555698213000) (lf 1080973874818842696) (lf 127555698213000) (lf 127555698213000)) (node (lf 128107668971721) (lf 8855401011470265925660) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 1130494775867523092) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3342661) (lf 7969741127546529169444) (lf 13624270987)) (node (lf 1369155863667130384) (lf 864786790262095888) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 53331750395921) (lf 7379508373079091216430) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091621) (lf 1130517868027969592) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 9002983994349209714758) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 131951865233436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 9371900858127027437632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132506990739664) (lf 1130538762373087342) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10551960982613777399822) (lf 1135014318951071772) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 117660629778496) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 1130522262853320712) (lf 1826911) (lf 1826911)) (node (lf 13872483031964266987576) (lf 8781695088973470040072) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 2483200005) (lf 3522845) (lf 7969930266636251168782) (lf 2483200005)) (node (lf 7315365933) (lf 1135039058432458864) (lf 7315365933) (lf 7315365933)) (node (lf 1053954476615417994) (lf 7084360459103108497438) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577798375) (lf 1130517865746268182) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 3342673) (lf 8781587017975575740452) (lf 95118293049477)) (node (lf 31339638464533) (lf 900819985864507408) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 7896107279136445759534) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1130522267014070342) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 107215269134352) (lf 9076861048134287851600) (lf 117110136283269)) (node (lf 94905178124558540946620442) (lf 95669054717996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509769) (lf 9371954905720602493000) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329169461) (lf 6124985639985762959368) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15033958556) (lf 918828892922937388) (lf 15033958556) (lf 15033958556)) (node (lf 1459221260487196744) (lf 123158993305676) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 17114587295) (lf 1130493675819008012) (lf 17114587295) (lf 17114587295)) (node (lf 9335178535360133824700) (lf 7674512144379207122956) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 7969732111551181389844) (lf 4764852231)) (node (lf 3154468903) (lf 14227767312) (lf 3154468903) (lf 3154468903)) (node (lf 1062970472298815690) (lf 9372080983420424912926) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16175145189) (lf 936838887815544859) (lf 16175145189) (lf 16175145189))) (node (node (lf 43432789794827) (lf 3473761) (lf 8560181054193896308774) (lf 43432789794827)) (node (lf 134702591025301) (lf 1080973869248479248) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530389) (lf 8265042163909842763828) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773485231) (lf 1071971070926241872) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118208171532435) (lf 139648916504592) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 109962840309806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 9298167936022699835476) (lf 1827027) (lf 1827027)) (node (lf 7986667575) (lf 9002749773083725561864) (lf 7986667575) (lf 7986667575))) (node (node (lf 15369412773) (lf 95668451000366) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575462789314) (lf 131955757547606) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 876647) (lf 1130533258238197772) (lf 876647) (lf 876647)) (node (lf 1040449) (lf 7674674273965792755724) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1188959098322862084) (lf 3506487) (lf 9076861015148939018260) (lf 1188959098322862084)) (node (lf 1071961176664260750) (lf 900806791724777488) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929465414) (lf 900814488709169196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 1130517866820010022) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140973577) (lf 3162479) (lf 8560226100085774745656) (lf 1140973577)) (node (lf 93696104730989123407855638) (lf 1144037459110920208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 8265105215404137693238) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129722695761) (lf 1071984265065775208) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269899) (lf 16107462768) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 138550545711156) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 698136016694919176) (lf 8389369941) (lf 8389369941)) (node (lf 7986913337) (lf 8707754990291166740488) (lf 7986913337) (lf 7986913337))) (node (node (lf 15503515783) (lf 1080971125167358006) (lf 15503515783) (lf 15503515783)) (node (lf 5973352521) (lf 8264961085922410414108) (lf 5973352521) (lf 5973352521)) (node (lf 1990819) (lf 1130512367651176462) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 8781695091172493295628) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 6051198666989325418510) (lf 155653)) (node (lf 12416508041) (lf 1080969474624847936) (lf 12416508041) (lf 12416508041)) (node (lf 7047028745) (lf 7527172387765978988572) (lf 7047028745) (lf 7047028745)) (node (lf 860261) (lf 1044920335231418382) (lf 860261) (lf 860261))) (node (node (lf 1188989885118226436) (lf 3440955) (lf 8560027923010472411158) (lf 1188989885118226436)) (node (lf 7583686701) (lf 783720896249823248) (lf 7583686701) (lf 7583686701)) (node (lf 1712209) (lf 8855355984270085161004) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630988) (lf 1062940781927301158) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5435957261) (lf 3359091) (lf 9002983986652628320312) (lf 5435957261)) (node (lf 105015777091751) (lf 94568469331996) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415315) (lf 9298059838636526469184) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584161873) (lf 1130538761970434152) (lf 7584161873) (lf 7584161873))) (node (node (lf 10478164998020038606860) (lf 17047249022) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 12214452278) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 738675560167014408) (lf 15101305045) (lf 15101305045)) (node (lf 7986683961) (lf 8560226073697495678984) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1335443) (lf 3326223) (lf 7674593210272011567118) (lf 1335443)) (node (lf 11611234443) (lf 1135019269370642508) (lf 11611234443) (lf 11611234443)) (node (lf 972891882211819656) (lf 9372080982320913285148) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7449944167) (lf 1130531059751780372) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888523) (lf 3293511) (lf 7674674287159932289060) (lf 24740957888523)) (node (lf 12282405043) (lf 1008901980485435408) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298487312) (lf 8264961095818015064110) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507057627309) (lf 1062950677531951160) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46731190509573) (lf 3506559) (lf 9076861042636729712710) (lf 46731190509573)) (node (lf 4362543159) (lf 98966650126366) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 9372026958916594040896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662515) (lf 8707493781512778776584) (lf 16443662515) (lf 16443662515))) (node (node (lf 14966579343) (lf 878297595452440606) (lf 14966579343) (lf 14966579343)) (node (lf 1581121) (lf 112163608428616) (lf 1581121) (lf 1581121)) (node (lf 6376054863) (lf 1071941932593037320) (lf 6376054863) (lf 6376054863)) (node (lf 2072827) (lf 9076861008551869251592) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074084997) (lf 3490079) (lf 9076734911060837531662) (lf 11074084997)) (node (lf 130303739125925) (lf 1144052856904466556) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315529805) (lf 9298059819944828796958) (lf 7315529805) (lf 7315529805)) (node (lf 16040911015) (lf 1062934734277804054) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095354028164) (lf 3424599) (lf 8781623046772594769956) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 900825483422728208) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1008901980485697582) (lf 14430134419) (lf 14430134419)) (node (lf 61030076637231) (lf 1071965573368102982) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7822230220957683957892) (lf 112161125400592) (lf 9076861061328427384936) (lf 7822230220957683957892)) (node (lf 2056381) (lf 112161729380396) (lf 2056381) (lf 2056381)) (node (lf 123159866671304) (lf 1135019264605536332) (lf 123159866671304) (lf 123159866671304)) (node (lf 139104664461493) (lf 8781316786604770230280) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1400995) (lf 1080971124496269356) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 14362001486) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 891797947766325260) (lf 123710025179345) (lf 123710025179345)) (node (lf 1148555360443678942) (lf 7305649320498383061004) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 7674737328758622568468) (lf 10134560903)) (node (lf 7449468943) (lf 17046683664) (lf 7449468943) (lf 7449468943)) (node (lf 1062970472298815628) (lf 7895990184446622285868) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7449976939) (lf 1044925283906158628) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911371) (lf 3342691) (lf 8781587019075087368230) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 1080976068271767568) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990910679573217428) (lf 8265096207105371308084) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1144046262788374702) (lf 1130538760359821392) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 963857191810515078) (lf 13087653934) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107765) (lf 123156980039726) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 9298240000213807661152) (lf 2056403) (lf 2056403)) (node (lf 135805995245751) (lf 8707610875103090622472) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368103) (lf 1135014320159031342) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 139653010145376) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 698139315632504846) (lf 1990885) (lf 1990885)) (node (lf 1024097) (lf 7969885229540465754124) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 7305586271203111387150) (lf 1106053)) (node (lf 15637880997) (lf 1144021520621748288) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745161) (lf 9298077833243826683932) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 1130534357884059662) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3350935) (lf 8707836062781040951318) (lf 1138699)) (node (lf 4362444817) (lf 900814488306286608) (lf 4362444817) (lf 4362444817)) (node (lf 44535523155985) (lf 9298113870836938735660) (lf 44535523155985) (lf 44535523155985)) (node (lf 110016824881924623227781164) (lf 1098969578946330662) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1543675923) (lf 3449251) (lf 8707800060372300988486) (lf 1543675923)) (node (lf 135802102669463) (lf 105563585773596) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881943) (lf 9298077853035035983936) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074449) (lf 1130537662727225452) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832345229) (lf 878297595318222876) (lf 14832345229) (lf 14832345229)) (node (lf 8523341871) (lf 131953610063926) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 828747552714588168) (lf 14832804045) (lf 14832804045)) (node (lf 7852597337) (lf 9076734907762302648328) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 872488965) (lf 3162391) (lf 7969822180245194080270) (lf 872488965)) (node (lf 8633859947400709554314) (lf 139651063988302) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874766045320) (lf 8264916051025648255006) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7449927751) (lf 1107970730417373204) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 3539277) (lf 8560181053094384680996) (lf 42334217805837)) (node (lf 16308953267) (lf 864790088797028368) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579145) (lf 7379562416274619760686) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127393965) (lf 1098979474550980664) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182981059645083369476) (lf 107212852920336) (lf 9002983999846767853648) (lf 10182981059645083369476)) (node (lf 12416639157) (lf 10603839518) (lf 12416639157) (lf 12416639157)) (node (lf 6510288983) (lf 8855355999663247949896) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 7305550239107557474312) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15101075615) (lf 1080971123556745246) (lf 15101075615) (lf 15101075615)) (node (lf 12953575609) (lf 123158724870216) (lf 12953575609) (lf 12953575609)) (node (lf 6375989279) (lf 1107970729612066824) (lf 6375989279) (lf 6375989279)) (node (lf 2072701) (lf 6789041407241773760524) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3260709) (lf 9076770939857856561166) (lf 1105927)) (node (lf 846771849111306380) (lf 11677319184) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947084) (lf 1008893184392675358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 1098963531296833558) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828892453707908) (lf 3440987) (lf 9076843009546522525732) (lf 918828892453707908)) (node (lf 101716973740181) (lf 1135012667535654928) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933397) (lf 8265105211006091182126) (lf 5704933397) (lf 5704933397)) (node (lf 110621361578709332567638062) (lf 1107994370387132486) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 47830836371475) (lf 117658683621392) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056383) (lf 123156845821996) (lf 2056383) (lf 2056383)) (node (lf 778323) (lf 1135023662652096590) (lf 778323) (lf 778323)) (node (lf 1135041812513980596) (lf 8707538817509052563464) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10773348923200854310916) (lf 1144021519279570988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687948871) (lf 17046683726) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101305049) (lf 972862741059141644) (lf 15101305049) (lf 15101305049)) (node (lf 9408965512754617893054) (lf 8707601870102859120652) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208351879) (lf 3375413) (lf 8707800032884510294036) (lf 11208351879)) (node (lf 131403384971431) (lf 900805692213133328) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523106831) (lf 8264952087519248678956) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 1098968479434702884) (lf 15906726059) (lf 15906726059))) (node (node (lf 95667109314694) (lf 3309929) (lf 9076861025044543668262) (lf 95667109314694)) (node (lf 31339772698647) (lf 117653516173328) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 9372080995515052818484) (lf 1761367) (lf 1761367)) (node (lf 7584211053) (lf 1071975468972752984) (lf 7584211053) (lf 7584211053))) (node (node (lf 7896026205551422750854) (lf 13423108168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 100067638165556) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 85221681618958) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050111280365782) (lf 7969822176946659196936) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10847144907794593103878) (lf 954862087988478004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528713) (lf 6346391615862070296604) (lf 4899528713) (lf 4899528713)) (node (lf 1990887) (lf 738675560569667598) (lf 1990887) (lf 1990887)) (node (lf 8389402689) (lf 7969930265536739541004) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 6789140487533087719438) (lf 1597573)) (node (lf 127555698213028) (lf 109964249645128) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107668906183) (lf 1134992876326469660) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 1130538755930636302) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3227973) (lf 6789149506826970382372) (lf 11476770955)) (node (lf 1369129474180087824) (lf 1080958476085461008) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 53331750412305) (lf 9298239971626505338924) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127639757) (lf 891813891691561016) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161191059) (lf 3416479) (lf 8560262136579375169606) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 116558702215196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1144019866924728384) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085498367919587536) (lf 1099009161364930670) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551816850382935736334) (lf 1080953531236483100) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 112163071557696) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 936833943771676680) (lf 14832738461) (lf 14832738461)) (node (lf 860217) (lf 9002983960264349253640) (lf 860217) (lf 860217)))) (node (node (node (lf 1409392645) (lf 3440925) (lf 7969885230639977381902) (lf 1409392645)) (node (lf 4094009381) (lf 1135030262339436640) (lf 4094009381) (lf 4094009381)) (node (lf 5302214667) (lf 8264925058224903012382) (lf 5302214667) (lf 5302214667)) (node (lf 6912794663) (lf 891797948437413910) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 3178833) (lf 7969930278730879074340) (lf 95118293049483)) (node (lf 31339638579237) (lf 954862082686615568) (lf 31339638579237) (lf 31339638579237)) (node (lf 131955422757064) (lf 7527172397661583638574) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298240007368015970476) (lf 936857584546742342) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516339626117) (lf 95668450738192) (lf 9076843033735778336848) (lf 99516339626117)) (node (lf 1007677) (lf 131951999451166) (lf 1007677) (lf 1007677)) (node (lf 6510288969) (lf 9298113886230101524552) (lf 6510288969) (lf 6510288969)) (node (lf 8389566549) (lf 9002650693891923230728) (lf 8389566549) (lf 8389566549))) (node (node (lf 123158188507292) (lf 864785697394393132) (lf 123158188507292) (lf 123158188507292)) (node (lf 1663171) (lf 13690847308) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 1130484879725854732) (lf 15101321375) (lf 15101321375)) (node (lf 1139548161054703804) (lf 8559928838321111941132) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 9076861011850404134926) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 13422362640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 8855401012569777553438) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145191) (lf 828752501791981604) (lf 16175145191) (lf 16175145191))) (node (node (lf 43432789811215) (lf 3318163) (lf 7969822193439333613606) (lf 43432789811215)) (node (lf 134702859493557) (lf 954873077803057168) (lf 134702859493557) (lf 134702859493557)) (node (lf 7852433429) (lf 8264961099116549947444) (lf 7852433429) (lf 7852433429)) (node (lf 140203907735783) (lf 1130531063778312272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10256777031044682629126) (lf 131954482479120) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1400987) (lf 98967723868206) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 1080987063388209230) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 7969732104954111623176) (lf 2023543) (lf 2023543))) (node (node (lf 11611185285) (lf 900827139535339566) (lf 11611185285) (lf 11611185285)) (node (lf 12027736550504451858438) (lf 138552693194836) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 843877) (lf 1130531059214909452) (lf 843877) (lf 843877)) (node (lf 8523849793) (lf 8560036924712169029644) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 9002983966861419020308) (lf 13356032135)) (node (lf 855780147877691534) (lf 1080949679992307728) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61029271330887) (lf 8855301941074556616748) (lf 61029271330887) (lf 61029271330887)) (node (lf 1941613) (lf 891803996086911014) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 3195245) (lf 8707755016679445807160) (lf 9346855575561)) (node (lf 34638307581975) (lf 1080980466318344208) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254295) (lf 9371846809433940754486) (lf 65426915254295) (lf 65426915254295)) (node (lf 925807) (lf 1130538760896692312) (lf 925807) (lf 925807))) (node (node (lf 1286299) (lf 14228414548) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 12080234548) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 130852286586990) (lf 8389402717) (lf 8389402717)) (node (lf 1144050110474928310) (lf 7674737322161552801800) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 11745419399) (lf 878307492667850806) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745223) (lf 774704903049543708) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 828747553117241358) (lf 1925315) (lf 1925315)) (node (lf 7584096321) (lf 8560262104693537964044) (lf 7584096321) (lf 7584096321))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 8560027918612425900046) (lf 1597575)) (node (lf 127555698196616) (lf 1135017070347386952) (lf 127555698196616) (lf 127555698196616)) (node (lf 119311039013001) (lf 9371909845535072895004) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 891797948303196180) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 3162439) (lf 8560036937906308562980) (lf 13624500363)) (node (lf 1369155863667114000) (lf 900815587817930768) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 62127843418129) (lf 8264952088618760306734) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823949) (lf 972878684984377400) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220629) (lf 3359103) (lf 9076770970644182138950) (lf 1220629)) (node (lf 9076653868811560468630) (lf 138548935098396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 8855446067257749012544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1990771) (lf 5239505895649074839560) (lf 1990771) (lf 1990771))) (node (node (lf 86441664369572064459407374) (lf 1144003926019784732) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 123158187999296) (lf 17114325175) (lf 17114325175)) (node (lf 6510338135) (lf 1044920334828765192) (lf 6510338135) (lf 6510338135)) (node (lf 1024123) (lf 9003056017858387312648) (lf 1024123) (lf 1024123)))) (node (node (node (lf 172037) (lf 3359007) (lf 8560226076996030562318) (lf 172037)) (node (lf 7315234829) (lf 1135039060579942512) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 7822230222052832739358) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 972862741730230294) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093893) (lf 3375445) (lf 9002947946860493013028) (lf 112710479093893)) (node (lf 64325255864357) (lf 918834384642424848) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 8265042160611307880494) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 1044943975603830854) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 810733704834072708) (lf 109955994902544) (lf 9076870055333542608976) (lf 810733704834072708)) (node (lf 1564861) (lf 98967589650476) (lf 1564861) (lf 1564861)) (node (lf 123709622493385) (lf 9298239987019668127816) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664576213) (lf 7305577260705321746440) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 303139) (lf 918841537910636588) (lf 303139) (lf 303139)) (node (lf 1459212463857270788) (lf 131955086458956) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1843297) (lf 747682759690207244) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 8559955859918876213260) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 8560027921910960783380) (lf 2617434119)) (node (lf 4228243495) (lf 14362001424) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989769868) (lf 7084333445201925619756) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15638241481) (lf 936838892849070116) (lf 15638241481) (lf 15638241481))) (node (node (lf 43433863667727) (lf 3514795) (lf 9002902911963730853926) (lf 43433863667727)) (node (lf 134702322458773) (lf 1135017065582231568) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007239381) (lf 9298059832039456702516) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203773452463) (lf 1130534362313244752) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488007) (lf 139651063988240) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 112161863598126) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 9372081013107238862932) (lf 1827019) (lf 1827019)) (node (lf 65428660084791) (lf 6789149491433807593480) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 15369281669) (lf 107214061289518) (lf 15369281669) (lf 15369281669)) (node (lf 963880284776317062) (lf 138552827412566) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 843811) (lf 1071941932861472780) (lf 843811) (lf 843811)) (node (lf 8523751521) (lf 8560117989505461846028) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 9740205138888510980100) (lf 3277113) (lf 6125057705276382412822) (lf 9740205138888510980100)) (node (lf 1071961176664227982) (lf 918821190502694928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100948774286038799349235726) (lf 7822320301741961707564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 972868789379727398) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898505) (lf 3244399) (lf 8707800052675719594040) (lf 44531361898505)) (node (lf 93696104703966975552176150) (lf 1135039055815114768) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 8855401025763917086774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584194665) (lf 1130534363923857512) (lf 7584194665) (lf 7584194665))) (node (node (lf 1286173) (lf 16107724912) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 139650057355316) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1130481580922486792) (lf 6241820701) (lf 6241820701)) (node (lf 974953) (lf 8781541966586139164680) (lf 974953) (lf 974953))) (node (node (lf 8486322024707295297670) (lf 1144021519950659638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094345) (lf 9371765730346996776988) (lf 7047094345) (lf 7047094345)) (node (lf 8929278100447367282850) (lf 936833944174329870) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 9003056020057410568204) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 7674512145478718750734) (lf 155655)) (node (lf 15637880999) (lf 1080971125838446656) (lf 15637880999) (lf 15637880999)) (node (lf 57730333810761) (lf 7822320292945868685340) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258149) (lf 1130531059349127182) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490004103) (lf 3473723) (lf 7305658333195195957270) (lf 13490004103)) (node (lf 4362461201) (lf 810742494416699408) (lf 4362461201) (lf 4362461201)) (node (lf 44535523156041) (lf 9298077842039919706156) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623630630956) (lf 1130533259983028262) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5435957257) (lf 3424627) (lf 9076861034940148318264) (lf 5435957257)) (node (lf 135802505339063) (lf 95667980976156) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 9371846814931498893376) (lf 119311441748119) (lf 119311441748119)) (node (lf 925777) (lf 1071986464089030764) (lf 925777) (lf 925777))) (node (node (lf 85837127663780156267462668) (lf 774708756574732316) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309023) (lf 116560447045686) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 1130493675550572552) (lf 15101305037) (lf 15101305037)) (node (lf 958569) (lf 8707800026287440527368) (lf 958569) (lf 958569)))) (node (node (node (lf 1597587) (lf 3457297) (lf 7969741115451901263886) (lf 1597587)) (node (lf 15772000427) (lf 1144026468625399884) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747592) (lf 7379472335485979164702) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986815079) (lf 1062934734143586324) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957921293) (lf 3342663) (lf 9076626836764408348708) (lf 24740957921293)) (node (lf 12148170899) (lf 1080959575597105168) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298454544) (lf 8855256906177794457646) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 139104127590605) (lf 1130533261190987832) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 138551552344099) (lf 8560262142076933308496) (lf 46732801187861)) (node (lf 4362543157) (lf 105563719991326) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 9372081002112122585152) (lf 1777753) (lf 1777753)) (node (lf 16577880275) (lf 9076428662987640897544) (lf 16577880275) (lf 16577880275))) (node (node (lf 8191210140077751713934) (lf 900827138461597726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532543) (lf 13422411848) (lf 532543) (lf 532543)) (node (lf 8523604055) (lf 1130534357481406472) (lf 8523604055) (lf 8523604055)) (node (lf 2089211) (lf 9003083039456151584776) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 8560262105793049591822) (lf 10000375941)) (node (lf 130303739125901) (lf 10469212176) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448781) (lf 918821190637289502) (lf 5436448781) (lf 5436448781)) (node (lf 16577781959) (lf 1130533258909286422) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 3473751) (lf 9076770951952484466724) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 954868679756480528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 1080959575597367342) (lf 16309182611) (lf 16309182611)) (node (lf 69826438094895) (lf 1130534361642156102) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954862087519248516) (lf 112163272884240) (lf 9076870070726705397868) (lf 954862087519248516)) (node (lf 1564851) (lf 11543363628) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 1144026463994495052) (lf 778333) (lf 778333)) (node (lf 139104664330421) (lf 6124994647185017716744) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1466531) (lf 1135001675037114412) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 15033172046) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101321433) (lf 1130512367516958732) (lf 15101321433) (lf 15101321433)) (node (lf 1148555360443678910) (lf 7674584201973245181964) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208302727) (lf 3211569) (lf 8560181044298291658772) (lf 11208302727)) (node (lf 61026049777679) (lf 774704900767711248) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139655) (lf 8855220876281263800364) (lf 44535523139655) (lf 44535523139655)) (node (lf 109412288176133265261412394) (lf 1062939682415673380) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 96217938911367) (lf 3539303) (lf 9076734924254977064998) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 1135019264605519888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070630109332) (lf 8855446060660679245876) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1144046262788341934) (lf 1044953871208480856) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 963870386419851410) (lf 12080930868) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094009373) (lf 131953073193006) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 9372026976508780085344) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 9002758780282980319240) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30239724199943) (lf 1144009973803499566) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436416071) (lf 138554572243056) (lf 5436416071) (lf 5436416071)) (node (lf 1876163) (lf 698140415144149006) (lf 1876163) (lf 1876163)) (node (lf 1024065) (lf 8560181039900245147660) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 7674521152677973508110) (lf 1138821)) (node (lf 15637717129) (lf 918844280247222307) (lf 15637717129) (lf 15637717129)) (node (lf 119311039013063) (lf 9371864809538799108124) (lf 119311039013063) (lf 119311039013063)) (node (lf 958565) (lf 1098963530759962638) (lf 958565) (lf 958565))) (node (node (lf 1006739467) (lf 3547567) (lf 9003074039953478221846) (lf 1006739467)) (node (lf 7583834157) (lf 918828887084204048) (lf 7583834157) (lf 7583834157)) (node (lf 62127843434569) (lf 8265105209906579554348) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091627) (lf 1130537658029604902) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570207763) (lf 3187075) (lf 8781587036667273412678) (lf 5570207763)) (node (lf 135801968418967) (lf 109961632350236) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 9371864829330008408128) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856721) (lf 1108015258624950299) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 121506572181645) (lf 878307490923020316) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341855) (lf 138550679928886) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1130504670667014152) (lf 16980353237) (lf 16980353237)) (node (lf 7852597305) (lf 8560262102494514708488) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1409359877) (lf 3277079) (lf 8781478919489890746382) (lf 1409359877)) (node (lf 1417261) (lf 1080980471888609364) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7084333437505344225310) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 747682760361295894) (lf 7449927719) (lf 7449927719))) (node (node (lf 80999653353768227677749252) (lf 3359055) (lf 8707755005684329529380) (lf 80999653353768227677749252)) (node (lf 16308920467) (lf 900818886352863248) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353741) (lf 864786791201767470) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007368016167116) (lf 1130537659237564472) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516339626131) (lf 94568939094032) (lf 8707908152260916215888) (lf 99516339626131)) (node (lf 12953526455) (lf 116558836432926) (lf 12953526455) (lf 12953526455)) (node (lf 5973401673) (lf 963880277192065096) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 7674485120582419595272) (lf 2007157) (lf 2007157))) (node (node (lf 15101075613) (lf 1135014319085289502) (lf 15101075613) (lf 15101075613)) (node (lf 12953559225) (lf 131954818023496) (lf 12953559225) (lf 12953559225)) (node (lf 8523603999) (lf 1130538755527983112) (lf 8523603999) (lf 8523603999)) (node (lf 8389566573) (lf 7305550241306580729868) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 8707908115977032499214) (lf 1006706695)) (node (lf 1062952877763674276) (lf 12080021520) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323595) (lf 1080950779504345118) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 1130537656955863062) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3473755) (lf 9003074047650059616292) (lf 1171471)) (node (lf 134702322573461) (lf 1144019866924613648) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852466261) (lf 8855401021365870575662) (lf 7852466261) (lf 7852466261)) (node (lf 110621361578709332299202606) (lf 1130538759688732742) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47832446984211) (lf 123156241842192) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466539) (lf 131952938975276) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 1008923970718318670) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041812513849524) (lf 6125057697579801018376) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10773348927598900822020) (lf 878307492130979886) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834057990151) (lf 117661971955796) (lf 47834057990151) (lf 47834057990151)) (node (lf 15101305041) (lf 1044912086343442444) (lf 15101305041) (lf 15101305041)) (node (lf 1040509) (lf 9002749775282748817420) (lf 1040509) (lf 1040509)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 8781587009179482718228) (lf 13355835527)) (node (lf 131403384971407) (lf 918820090991050768) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806735) (lf 7527091331768779194412) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 1107975678689460260) (lf 16040943819) (lf 16040943819))) (node (node (lf 95668115988618) (lf 3342697) (lf 7674737348549831868472) (lf 95668115988618)) (node (lf 65424767508519) (lf 131948912164880) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587207) (lf 7896107283534492270646) (lf 48934106587207) (lf 48934106587207)) (node (lf 7584211053) (lf 1098997066737025112) (lf 7584211053) (lf 7584211053))) (node (node (lf 1269787) (lf 13423370312) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 105565196386356) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 90170356359204) (lf 1810525) (lf 1810525)) (node (lf 1144050111280365750) (lf 8781478916191355863048) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10847144912192639614982) (lf 1135006073083625524) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852103) (lf 7526983236581629083676) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892547) (lf 738668412469018638) (lf 1892547) (lf 1892547)) (node (lf 925793) (lf 8560226075896518934540) (lf 925793) (lf 925793))))) (node (node (node (node (lf 1138823) (lf 3440907) (lf 7305649321597894688782) (lf 1138823)) (node (lf 127554490237064) (lf 963880284506996808) (lf 127554490237064) (lf 127554490237064)) (node (lf 119310502125705) (lf 1144000075715428380) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 738675560972320788) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3260741) (lf 7305658340891777351716) (lf 13624254603)) (node (lf 1369155863667130412) (lf 1135001672419213328) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 62127843434513) (lf 9372026947921477763116) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127639725) (lf 1130512370469748792) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 3473789) (lf 8707836089169320017990) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 117658213859356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 8855392024062220468288) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507124990160) (lf 1130537662861443182) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10551960965571011592206) (lf 1080971123422527516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 12885540928) (lf 17114341567) (lf 17114341567)) (node (lf 16980353181) (lf 1130517864806744072) (lf 16980353181) (lf 16980353181)) (node (lf 729145) (lf 9076770936559321677832) (lf 729145) (lf 729145)))) (node (node (node (lf 2483134469) (lf 3473693) (lf 8560181040999756775438) (lf 2483134469)) (node (lf 3020201997) (lf 1135030264486920288) (lf 3020201997) (lf 3020201997)) (node (lf 15772262603) (lf 8855220868584682405918) (lf 15772262603) (lf 15772262603)) (node (lf 108203214782563847118569510) (lf 1130512368188047382) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 112710479093899) (lf 3211601) (lf 8560226089090658467876) (lf 112710479093899)) (node (lf 29140480991253) (lf 1135006070465789968) (lf 29140480991253) (lf 29140480991253)) (node (lf 131956429430988) (lf 900815588220796974) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298226494919463764140) (lf 1130517868967493702) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670533) (lf 107214061027344) (lf 8781713142954398154832) (lf 117108525670533)) (node (lf 516147) (lf 138549069316126) (lf 516147) (lf 516147)) (node (lf 123709622509781) (lf 9298122893429356281928) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389566517) (lf 9076437670186895654920) (lf 8389566517) (lf 8389566517))) (node (node (lf 123158188507292) (lf 900814488306286627) (lf 123158188507292) (lf 123158188507292)) (node (lf 1728707) (lf 116561923440716) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 698140415009931276) (lf 17114587351) (lf 17114587351)) (node (lf 1139548161054572732) (lf 8707502790911056789516) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 7305649324896429572116) (lf 1543626759)) (node (lf 1062952877763625100) (lf 13690830864) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 9298239963929923944478) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257865) (lf 891802896575283236) (lf 15638257865) (lf 15638257865))) (node (node (lf 43433863553039) (lf 3375457) (lf 7674737338654227218470) (lf 43433863553039)) (node (lf 101716973625493) (lf 963880277192015888) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 7822284277342989189172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058031) (lf 1062963871671484496) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044238822162438) (lf 138549404860432) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056363) (lf 100067235512366) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 1144037459110920270) (lf 2056413) (lf 2056413)) (node (lf 8523800663) (lf 8707601867903835865096) (lf 8523800663) (lf 8523800663))) (node (node (lf 15369347237) (lf 918829992434565166) (lf 15369347237) (lf 15369347237)) (node (lf 12027736550504854511622) (lf 139652204838996) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 876645) (lf 1062926485121359884) (lf 876645) (lf 876645)) (node (lf 1040497) (lf 8707610877302113878028) (lf 1040497) (lf 1040497)))) (node (node (node (lf 7305658333200028598407) (lf 3408183) (lf 9003056024455457079316) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 1134992876326060048) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 52232104501263) (lf 9371810775139363586092) (lf 52232104501263) (lf 52232104501263)) (node (lf 59930564993069) (lf 1130512369261789222) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1140973581) (lf 3244397) (lf 8781541992974418231352) (lf 1140973581)) (node (lf 65424633159703) (lf 1135023662652096528) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 8265060179407863906358) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584211025) (lf 1062977065811017832) (lf 7584211025) (lf 7584211025))) (node (node (lf 1302683) (lf 15033983072) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 123157382692916) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 134150821470324) (lf 6510321693) (lf 6510321693)) (node (lf 9372058511608756486326) (lf 7969885227341442498568) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15503581351) (lf 900827140072210486) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 8264925057125391384604) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925283) (lf 1130504671069667342) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 8707836057283482812428) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3162383) (lf 8781388847497343172622) (lf 1204363)) (node (lf 1400875) (lf 1144024269602144328) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 8855446047466539712540) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 1130512368053829652) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 9002758795676143108132) (lf 7453250302387237781643)) (node (lf 1466419) (lf 918829986595848208) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 7084369475098456277038) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823917) (lf 1130522266074546232) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 29139004465171) (lf 3383707) (lf 9003056051943247773766) (lf 29139004465171)) (node (lf 1515577) (lf 139648446742556) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 9298167925027583557696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 111830139851395719213236274) (lf 7674476113383164837896) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671546511) (lf 1144021518205829148) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 131954281152576) (lf 12819226783) (lf 12819226783)) (node (lf 6510338127) (lf 1130531058946473992) (lf 6510338127) (lf 6510338127)) (node (lf 1040507) (lf 9076842994153359736840) (lf 1040507) (lf 1040507)))) (node (node (node (lf 303109) (lf 3408159) (lf 8707800029585975410702) (lf 303109)) (node (lf 59926403915789) (lf 1144046257687216240) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448843) (lf 9297969747952281223198) (lf 5436448843) (lf 5436448843)) (node (lf 15638257831) (lf 1130522263792844822) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835717) (lf 3424597) (lf 9076734923155465437220) (lf 112711552835717)) (node (lf 64325255864341) (lf 100060793061392) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 8855337970971087274030) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574799) (lf 1130531063107223622) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954848892909928580) (lf 109962102112272) (lf 8707908156658962727000) (lf 954848892909928580)) (node (lf 1548467) (lf 100067101294636) (lf 1548467) (lf 1548467)) (node (lf 123159866687700) (lf 9372026963314640552008) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664576181) (lf 7674512142180183867400) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 319523) (lf 94568939372588) (lf 319523) (lf 319523)) (node (lf 1459221259950292996) (lf 138552156323916) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 6510321745) (lf 1130494775330652172) (lf 6510321745) (lf 6510321745)) (node (lf 8523800687) (lf 8707529812508821061644) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4764917767) (lf 3391789) (lf 8707601874500905631764) (lf 4764917767)) (node (lf 3154436111) (lf 15033171984) (lf 3154436111) (lf 3154436111)) (node (lf 1062963875027697804) (lf 7379481350381815316524) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175145161) (lf 936838890701586468) (lf 16175145161) (lf 16175145161))) (node (node (lf 81604190059559036492267526) (lf 3162467) (lf 9076689888258703278118) (lf 81604190059559036492267526)) (node (lf 6936804533563976614036) (lf 1144024264971190288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237781) (lf 918833285265195060) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144046262788374758) (lf 1098992668690514000) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118208171532423) (lf 10940022812) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 11677581358) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 8855446079352376918102) (lf 2056415) (lf 2056415)) (node (lf 69826975031351) (lf 7305658325498614562824) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413499013) (lf 1080959579020197934) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 139652339056726) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13060808272824844976162) (lf 1098963530625744908) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8523751489) (lf 8707691942095406694412) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 9740205138888510980100) (lf 3309881) (lf 6789140491931134230550) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 1080950779503951888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364581849158054887438) (lf 9298059827641410191404) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 68726792429645) (lf 1130522264866586662) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5435957263) (lf 3285391) (lf 8781587028970692018232) (lf 5435957263)) (node (lf 93696104730989123407757334) (lf 1144046255204073488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511405016791359471638) (lf 9371954895824997842998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 925805) (lf 1099005862830047336) (lf 925805) (lf 925805))) (node (node (lf 10478020865789331144716) (lf 16912769148) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091037) (lf 105565330604086) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 698139315229851656) (lf 8389369933) (lf 8389369933)) (node (lf 974905) (lf 9002902895471056437256) (lf 974905) (lf 974905))) (node (node (lf 12416508069) (lf 900827140743299136) (lf 12416508069) (lf 12416508069)) (node (lf 5436416009) (lf 864776895597117468) (lf 5436416009) (lf 5436416009)) (node (lf 1876069) (lf 1130517865209397262) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 8781713105571002810380) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p38282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c04152ed914a4b4c0f652eb80f2084a974c189008e4882973c63109e20f52972c10d02a54b8e3c390bca5c3398418685130a86059c3b885c703421f2c96fc64125bb1e1c8ec90bca5b742f426a9058a5b3138496bc2db02854b563b887730c824862969c8d510b54b462ae845aa59f1df485f52cd8c821ddc965c5f30dd1141e28685070ad94b2613081eca58f183c26783c0a58b0afc09645238ede1b6c2fe45218a42156c29152c380ea46e2960c4d107814afe0c49274a57b0bdc94f52bb806200b47e348a387aa055494b88a2a57318c427c83d4a56f23b495ac08125672354409431b8c8e01a41f0431986320d1c18d52b180824a1294fc1bf253d4abe0df825f03da037c956c8572557242441152a98a220f82953c011001a058a952c00d02c94a8e0df81ed25434964040529f8c5601740f7529d87660f6a94dc1bf021a0bb40f7929982ae216494bc8ff105d0ba603783de85cb0ba419f82e48ea7143c1ed416b8aae15441ce87c882cf05ac00c81668e9f044409e46b98ea617943a746b58d72178c35a48619206218294ac7370e723462949c311061a0852948c09301854a3e390874c860f0c1c181835aa51b0e6c1cf81fca5170e64189423f911a23ba0e6c1bd006e08fc0e652898222050a943c6690d6d4a1604980c6a507024c01447758e421d423b8c7710bda1dd2940c1c324ff19240fe52178726485a93ec0ed044a024c12a488b8676223c4454879921a21e293dc75b0eae2e4293cc24f04ae089406252778ede1db4188851ca4eb024c062527382f605d406244c189821cb2938c09301d549be0e28225005149b69228082a4d70154924526985de07ba933c2590dc5499631a83d2a4c70234076526180c20f5292fc05300c23dfa92ec34306aa093292dc1c30c8a17f286dc05300aa436a92cc6e51015495e12f8aa0956f082c1264ab5a4ae2adc39a8ab4a4af1cdc39c8af6a4ab01fc424c84924a724444064869921221a2928c65103da493e37288e8a49b243c432524ba47222d2924c3d3248f01fc922c89d121e202a8fcc01923f1490e20583f11b2549061118274917f243445f523f8bfa1ea4393856ca47b06fc429889d03de1d6c1ea523b9abe2be424a8d5092170c945c741d1837a46340e848039006242a91cc90f113948de2ac856b08b948d60de81cca4670194045523184ea1b8a917ca5d14a20544524522d8c721982912c7a9244948ae30283fd077d48a640e884aa44f1b8c111835aa44b1c8c2b652238e8e1eda910c111027d03362dd83a30f950326064800f0199487e3d385b70ed61f2290ec173071603740cd521b8e861cf42fe47b98f4e0e5c2d987c90c820dcc2c487b90cd2051a90cc5b32429485e111827aa42b1e9c1cb87caa42713f4908d18f1081483e5f08be30fd62e72906c5930f71051e3d287b70f721c8430d85fc8283050400881468ffb002c3fe87faa41719bc21d520980e60ecc28c864707c5481e1d087cca40b181c0e651d187664742901c39d0f8d4806270853ea3ff143c1f0426b813209ac07451fd833e47ee0b291f9803e03aa8fbc64723eb1c841868772a3e70ab41ad51f1854a0c528f6c19f23da03a28f7c51107c547b600f8164a3d70de41be81e2a3d304440b447cd8f4e1f3243ec8ff10f90f761d983dca3cf12fc2b651e5922220a247dc90f11f5478e7068e0b0ad947868ee88ea9133235444c51df833e058c00f80e8a3bb244442451db833e03ba8ecc7210ee5475e159833287bb144420783dca3ab10448e9c63d23914746288840f07c1473e089835aa383044402582dd028521460cf91c090032004428409f82f6027a8e6c09b01d5472e1d983dca3930ecc1ef51c78c9609da8dcc3b3237105b600f816ca38b1f9464c51ad87260ec241ed1ad1079470e4028842a38303ac00f8162a37f1e9c3e551bd8cd21b7a8ddc7a703fa191432487cca373192c1ef51b7838607f28dac36d076146ce08b8162a36304440b151af964e06ac58648af915e46b648f88d6826304dc0988028a357163427251a996a21fa45a751a787660f8a8d2c1ad035e2c0a8d1c3b30c960f8a8d0c1c30c9607f28cfc587095611728cec4bf09d1466e44a881d921220728ccc91f115d20ae47f882a91ef242447b51978e421d2a439c58708b920264048872a32b16241bc91938f4a1ee28c8c9111125230e48f88c2916720cc46c4805900a22ca42fc91510bd463e40188c4a31b226446a884ea3170dbc8b8518990e2243441a47c78f4e1f1a8c3c893122223aa8c2c17702f603aa8a6c5df229a23ca8c1c6690d6146061118276a2ff18ec330517d84461aac0eb824ea2f717843b751798bda17cc36f51778bc2178c36f4919900e24628bac6410edd45ce0e281c706b545c61118252a2df214c4878890a2db0d0413b516b80d603aa1c1c38311bd20ce48a8832a2d3074c1ba824c90df24544375167876a0edc2b65165928224fc014516388a215b28b0c7210e9d457e29484bd09ad457603983dea2b7088c1ba835aa2b305c42c18182a2af2b4c06e8a7a91bf0a8417d46e7908e1b96487885281e31b942f586e681df03bc00b80f08ff31fe446f85de90c7247c4315155822200a2489c9151225454e03180eaa2a3247c41e484591ba211248ec91f1239453e1ba824ea29b243c46f4807900e20e28a5c43708b5) (ReplayFast.packedGroup 6 0x1d329b3c0fb2032011c0c492bf0d324a429b2c4790d954cf6270933ca6c70cc40d853618a260c340b3535f85b613843a842cd85a60b341ad534da5ce4c6493452fb834a42a407d901902023f1c04980550baa00cc0408815269a223484c88a725f642fc07580ed04e607cc2ea83d509da39840668770a4d306fc93452a180664a829aec0fb25b640629adc6650d114d660868156834b0694028804f0202420c80c92db1f8d4d5e0239154a55318f41d992a8a6ab173426f8544834b00cc0d252a9882a4aa29a9c19f01d54d0e07d9018834b02040d290a9101a4bdc4888893268642d29a8c5ef0be200a29a6c1bf1026235442d934ca3f70f5427691faa68b0bdc95c926326334b4c45241a5834a42fc02a80fb020240647e392fb113a243c405803300aa020297dd2b921064b6e0cf927090ff224c48887cb901a02020d2c1a5215247fc85a8033268907f60288080834b00cc96d931902023f1c07d901900aa02040e180550c76398440a888d114e21fc0fe827104e642ec31683d509da49c43b881a50f9521fe40988d510fe2034488889305d64bea9a7c5150ad94d1e0198080a5b742640808fc701f64064049863500a606fc31d8033268e4b6c9a6c1ed2697096407652db82023f1c42a885d1222223444988a7077e0f041ea843d09da4afc8ec92daa693135485e534780a60bac9509262a68b4d0c4498911101a0204028920921054d0e01981011f8e0efc1e0843d09a24afc82c51ff876618ec20a91fea57f011c07d92bf20314d060c48047018921ae0d280ea8d8b42dc43586c4a6774914042533380aa4b9a986c72506b521ae2ea933910d61764986909900a64cca986d319261a21ae2ec85d521520154435863f0c72426485d803300fe204c46a885b259121ae854886b00aa4ce4019807f26764d0484c533ba17e081c3bf90a490d742a499c85ff267621ac84c8055010a4d062ec85d51026235442d81ed04b2098485d933f8e124ca2435d319038642d4854805500f221aa99dc0550baa00cc935807f101a2054409880b1222223446a890f0ff6229c42d887f105a0f54276933b21324bcc390933ca6774c64019933b267b183c85e533b8bfe1764390877305d607cc1889083260a043482c84e10ea20acc1d58328a673182c85c48e1922223842ef5337901a01f299ad25300f94c6e98190a48ebb024c07646c5a16e1d7498d86c4a66319a485d531ba63642fc99890a5040e42640df80530c664cce041881311aa216c0f6932ba656096431e8261265242ea934c63324d14cc697b90b526361e163c290bea65f19a4359408581060004042531ba5ee42d498d909900a6020c406891111261e5c98890a4a65b00cc1e0532b8e12098485d53298cd21b8a993c7090c721b8a992c4ed26470bac0b4486b81062054409888d11aa229c435932303fa109412c923d0cc14c8e97390bf0c7e0c4484184f307aa18b485d87090cd207cc37146c5a16e1b143ae531f87560a5298ec22f0d6548f637592fc8d8b42a498e90a5040e42640198635037e015498f81ed04b201fc935880d102a202c488888d121e2384453923d217e18ec97985f30e3a177c36290bb26431c24371531f80aa4bba98ec055006601fc40a88131016223446a890f114e216c98e90990c6a48f485f863b26164bca98ec055006601fc40988d510d621fc4068911112618540e1863f25f60bac19281fd04b20a5414d822f0dd60efc21e86b30cd21bd485d52fba61e00cc97d475da16e42e43ae92f7216a4c6c84c8053261a4294041880d1222224c98e803307820efc96384d12622132422590bd20b242fc7e382db05ee011c9449082a63b014c0df880d1026244446a889310b607bc31990bf262300cc1e092c709a24c4485e82db20b14c6e9869319840e429298bc833107d4c56115835aa4a7494c449531380664b1a988c03307824b1c26490bd0c2e1dd2986d2f726071e5c85a5301837e18cc17b81eea5ef18f4936c3b3082a0f7a3aed0b9216e42a402a926d006601fc40a8813111a2354453885b0eba0bac931909925ee42941858309217e4ae484152f780aa42dc019807f102a223445392f721064ae440988d50eba21fc4068911112642fc85b82eb25f71e2c1d590bd0652185c39082b3260e1d4297bc055006601fc40988d510b61d741759263213221ac980930ea4c706fc31a81ee8ebb0154019807f10262354435885b102a2234453880d12221fec3ae9083260642640df863503de0f540f6814f04b2097c005926320311d7698690a525f61d7497b52fb90262354435885b2602144c84c8167037e18d40f6825f25f54c36986930f8efe42fa986c63b0a261dcc985c72126131e2c85e530789920f02982c1530016064c04680db01e64062981c63f038607f4103825925fe4292980c63f0386081c18890a503fa096497fc6ff25fb0eac14d475da17e18d40df8e61101a20544098911111a235447088a710b60f540f781ed09da1d7412c81670bbe198c33290bb0c721ba41d185bb0f914be60df82ed25f14bee0cf9018a5f307bc977d2ef10a549b685a8797214a49b497bc207213149b685a90a924da18ec02a8083102a204c44688d5114e216c97987210f1242f297ac25f03d94bce0df863503de0f5417584ed0ee54bc612c80f2a4db42a485a8055217e49b497352ef921e)) (q (ReplayFast.packedGroup 6 0xf943a9450b810601f41f291d3216d028e03a83de810742dc0518f53042242a404180a31ea6019c84c863500c640640329083009a42dc85291fb10ba223445388f5216a142c31c863b217642fc23c84f907ad23d685483e900f921961d281b08a17429498790b72606020c0518f53009a42a4032908300ce42648fd8853121e219442e888d1202018c80c825f0c6a006c006801d002e01f41f290b70cc24c2c3758e611cba17f4331936521761c24368866f21721db41d592ff0a16141414b80f70ada08bc7e3818d018502c648888f4810742a40588082903f243c40f48fd921223f2058d0b7042202c291ec23d0c16112c9ad42bf80aa043415f4829a49a0a6215fc2f709f24a649314083a152020c15f482387ca022a15fc07d07d242d20d2c1bf2671020e04190a881474b148544083834a426431a8061037e429403e83e5216e4bac7a980831052179c2f485e10bc6185485c80a32032097c98881ed10aa214c42b8911121e24244498865104648f415f930720b204440218029011a4abc070819308f246c485d91770dc60e741148274a60f17fc983803d07850afe22582bea657067c0b24829834a4bac7a99099214a18d403081bf00fa0f9485b80a32032097c0f6885310ae243c484886510464c4491e86610c7242ec23c80e1011e0afa051c1a525d63d4c041807d07ca022c0079352810706949758f5321324294030807d07ca42dc84191fb10aa244441480a326e6185c85e9307007a020a051c1a521320184852908325d63d4c31a807d07ca028c85f84f925364dca051c1a521320184852908323f6214c487886525d63d4c03e83e5216e18ec33080a32032097c91e931181ee0afe3c28fc68147420c85281a525d63d4c03e83e5216e426403091fb10a6243c432863b0cc24dc482c885911fe20bc176810d02a6064c31a929b09da1bac42a891110521fec0df82bf007a003c020800b1f8e150426480e90256096405280a305310afe03e90b70c76069484c8061214a420c8fd8855122220a43fd8635037e416494d803d021a13b41e3800b011a0afc9ba937c857f420c08690a5099204b415f90bd0e421dcc3b6839d06260eac0e3833f05560ec450080289103247c440833aa58b0fb403e4813905e23fc40841a5a16e0824058c07d07da3d4a041c10d258901f685b81a500fa4cac037901900d23d4c039908300ea4264026801d010642d407d80b1010a0bdc4068813217e244446a889310b64bd42ea93108107105431e80fb0106204c46a885b25ea18cc3a990bea65701cc03480751ea60134037901921324294841930985da02c2981c6172611228e487880b268d02c60df80fb04be021492c81e880fb069485b807d042242dc0d288a300d6406498190991ea6013405890a8a5eb06fc97a48a3a606420c85490990c6a3d4c03e804d001a006499590b509e60f5444e890f10160204002802f2576228c82c819303124d8c09e532ba10642a498190991ea6013499553318e421db2995c0330c6a06fc9a28081217e203440a88130c76244444688d51126229c42d83d525e607b427685f30e42096413090bd2176183c37183c10cbe13242a053078c2e4d22981c20700fb01f4852930300ce018c03284212132429484182ed20322e0412f935d16b54b4e279932a80fb42a47a9931b009a01f4038806b21324064058c0330c6a02be12f92a280fb00cc852804d21064d0c84c806d2032420c026800d00324cc4969803300fa203440a8911111a224c40d88a726f242ec983813f02fa06247e3808f015e02c4117843d089642e499ec6150cd21c243595307a67a4c1a998c033009a4cc4969807ca6fb42f415f84d502594de6316847907a54cc682c810d00da406431f90a5009a006c00e880d102a244444688931052229c95c90bf26fa13b49bc84c9078204b415f85d50bfe182c85e83d321721c8423c93310bf94df6405890f105a205444688a7101a24443fd83d502aa0f442ee80db00154dee2f986e2a6f341649ba90bd26ef183c26a83c0a6eb185c39087510e961dcc152837905bd4d0e040925923f54cae31a936d23f54b4e0369342a3f70bb493141a5a16e06947a99375265606947a990b7042242a485293772106082484c91fb0116108498d51fb8c6a01840df800f002201047e380f72032067c074816323f6096417592d311494dde02f8209213218d4176926310aa2174488888d112620a445383d509da13cc85a84210a82022c264802b0086010482c8fc7077a0434054812aa6eb0ecc31e841907bd13ae270854489cf139c2a984eaa6e741649b8c04301154d36030934ca6df0dbc126532ba16e06947a9821126554db698c83d4a6d70f4c450c0e125562282969d2d303e14d9e2f186e2a6bb4a2c1cc834f04e94ce60f6829b249b4934429532ba14a29542109302a5f70d0413a47858082022a362c03d09a204341e0815711221766487882c834b42dc362878525f6069401985d90baa081c84c80530102204c46a885b03da4cac99c416d82da03a23c2d0a50f0a04047e347858f0a4d748414785834a4bec97b90b500660144040880d1026244446a88931052216c9b4909926ce1e129b4c5d90baa0bb40f75367a5f600cc31e83b3034a17fc0e1860b0c1e42e485e87210bfa4d9c82c84d1021a0ef4095812d087a05f415980c90d2e) (q (ReplayFast.packedGroup 6 0x5cc0cb41e9837e07a20f6c1bf03d907ae0df81ea8f831e7c3e0488d8802493a41dc88f107520964468824902b223440a47ff91aa1ffa452c8d511491fde48187f69157240c45548279206209a464c90d119121c64868870910b24544424817922a205a454c91511511c7e48f871e910f247c4434875923e21d245cc9091171206e488881a8017243c005471f920a1c7a464c9070e3d199e47886668c6f239c31b45df91c6177a2a7c8d30a9d2226467854e910f23242a748859196153a19dc8890675220e442833a9033221c19d481791060cea048c81701211fde40c809080171fdc00547ff8ffe002a90ec63500c211b41e9520d8c864a72905c05b26f147ae0309262a3a30fdc99942e987660ba28d0c1c3251913063d484c0839b18340e650bf80c2499285ec3b5241542d63d2920ca15316b490e43dd80e60f7284cc1c123d5420e03991d0823705e408d472d8f521cb2116c1c504591f163d387c48f931e9c3e4443b876a10ea0c8c1750321078e0e081e28ce71eac33947b78f4a1eda3dac7a50f691ece3d287b287c30ecc1f042b1838e0ac20d3c177034d1eee3d287ba87b7191c1ed5019873a487a066c7a70199095e03a91a082a7016c0309012800b0014854815300c2426402d901900fa095c032908310a242960b081f301dd420e03e80052152054c02d901923fa095a46ec4bf0a35001603e800511ba4aec85a4ad78bae1b2a46ec257000a1e643c0878d214a42fc85e851923ed234608892d684af01f446880672106095c02f90a90c964724841825700be42a403e8ad7082e4c6a12bcad700fa2344033815311ba192c47f425184a20d0412b4ad7a55e23468419099257e2b5a1f1c54f06760f8c468529b88024a6a95fc07d00ba054c00292bb86364b3a46ec8dd2635494603491c8a49f00f494d50bb8312396e09e801f0185237603e8153000a396c18d90bf0c4e458485d88dd113a42628b0c417216f01a482cc6432391237620b806923710c6e20b83b30a1e0c6a41cc83906760f8e46e8888847f0acc0a14153800a054c3c990b482a7054c00283e3214a08fc85f905925c52176446885ca0b301f402184e105b61c8496c814122c24d7c013802506fe165c2f085e3028d397e02192329cbb0c041ad4e5b8c0a00120a9c0050f2642a400283eb02a507c6031808a82a7397484c9059215207c40a99082905b003c0764153800a4b8c9a290bf021a001431487210c0a00f40a982eb113a42ec320877309da20b244ec1bf1139054e00286050c52054c26941f1a0b205240f8489d84c21bcc9284853a49e19420f8c0050c5218140f8882d87aa1fee45288d511da134e381865083e306fc002862909da07c493181ed05d61d6c13090b7217d07c600286050c52397c72d877d09a5054e0df80050c5201f447588e91222243c3fd882d10a62274005815303e20f4c06c8259260a018c80c4e5d9cba4abe102807c9127190433485fc89a700f442a885d1222223444988a709a5228e01e88eb11d224444878893113a134e1df83c107aa0f4c26984cd0b4a10c42a788a309f947f603291fc99df0bc427c8ceea55310b48e447538c8e1d4a85bd0b721754a6e30292c095af2b5c85a527f8c920c2c8ec51ef837e099c0f641ef837e07ba8d9c3a523ad42e60df937904ce4bb23aec2590eb942de96f80049f8f19049944f5381ea01fa730c07103860c4493f4e5d800a1e54852407d80fa2b5e3c98004957700bc04048cd89e60f5203ec07d216923160df92c89147231448688cc8a1b18ac97a43e38f2a0012138c6050c4a09ae37986508317040403f407d800a193c10b807d210601c40c583b30c9647ba0c5c0050c9e087403e9083042e3d4c854842700aa00141fc8629061201c40e188a309da0f5444e890f1016062c82c81110a1a01547308e5d26aa141c8b383e300564aec04b80288317015400283f9061201c47308e5d005e01fc07d810120323f1c0cf91df236609ac138835b03160ebc0d848a3800a059c0cf901901f62b5c55d875b25c242fa285c07523450f8e002862907f20f8c27683d5113a243c40588a511aa23b403f81011f8e4afc229850a87c700142a084e125c501f6002864f042e01f41d980750c9608fc85f850f07c508fe3be800480fb01f4002864f084d020e40a823f0ca101f67a980050c9e087410b807d05d6228c04148f5847e2052451c051000a18a41fc88a325720f5485f84ed0c924b72451c00507f2228c44e450ba1720f7e30086fd0ca101f603e8083a58642a203ec051000a0fe45c0830b065e07cc85f8b9316b64ae4143933a800b42dc041863d076601f41f2800507be3d4a002d0b7010618f41d9807d07ca001428540a3a4b201ea002c005014601f417b88f5217d145e28b934e91cb21742ef888d11c9457603992a889b7136c2b649018c7a23fe1d989008a1745748414005814606fc0298005217e18cc0f78853121e202c04180330a1601bc80c882f81f601ea002c07d07ca42dc041863d0146014c0df83db2106142c037901904be07a44298859121e23fc405882f00090f6e1d980730a320f82002c07d0146014c85b80830c7a0ecc1f2850b00de406407d807b000a055c27683da814742dc041863d076601f41f280a321314a6602e929a87bf01a41ef490187ca0f7a47ad0b7080642d4041863d0766) (ReplayFast.packedGroup 6 0x42561328aa0a10b1e54851507d8ce20254116505da0ba42b421090aaa0bb105c20c90c0a0af14b45ed50238b82129a576c46d15d94086305808f007208f4059919b077d407e002901d81fe296280bc4e3028540562de84a12475038e855806901c5404e85687992145402e222922a929b13441de48bb873a0d6a451c17d10b316f40d944f58b121eca095c643234d038e23791a70c864312004c2db09c5000e01a83e50006108420c8211001242543cb909a8013002480a87972035002600280590012488c8554009800a37ac3cb90a2800700d4043808907ca001410a88a3203a42746f590ad082e42ec860900b117642746f590ad21760ecc12f80ff00b24bd4071882510aa21640c9808d00060024047919123ca4a5c9638fcb219613d4866864723b20cbc0d8817d03124174268812a89eb421484e875505ee13d4528894d15464d64014839920ba044c18e500ba182402c3118633219a0c348ec87892195402e07f805901c620940c9808f02ca43247e54def8b0a13926f5c0592445228e01a83e5000a228c6f5901300ba18ac3828def202e2354811860525462274474901f0dca48e432090b90e421e1c8104def882e1e4c80d4deb800a00d445183e500ae37ac6f790970e0a11b4850500589e629726f7c03507ca4afc0024deb87ca105c95f87932135228e10a8035010e0f94002907d20ae37bc6f5900b2026405c315870502a61e4c30292a311d21b9491c91eb07aa0bac3ad91e91146401282bc005006a085483e83e520ae427c84b8705237711b402d90a18c524b5c1e9509f87ca0014315909f08da46ec962509f800a0164315909f05d6059c0c980e2a13f18ac1f281ef24ca1b948dd92baa0fb0f9420b907d257e402c80d87810f1a408c8fb9020a0fb41f484d87810f1a42848fb909ea57f18ac2868705257d4b3e0c4814097130bc427a8b88a3db40743ca9014a3bf10f406351878b0e116a864d0c1003e044408c905d09a2296c272858d0b22031285dc46f234e190c86448bb8c46469a01ac005117600d485d8067235e405c104901d0c521c1495188eb23221e148408faaa17722ec00280ff14a9420601c91de806b22ec01a91872102404c8058211202a0bb41d58b8117260e441d8833f062542068c388bb006a001497582112176420484b90a300ae03fc8f65187a59e00d480590131176407400292f3202e18ac970930b091a001480e8705175613cc80d854109921814951918707754c2e45d8a54a5c74db40f752e18e0a4bcc80b862b217e4b5e91c92baa59f4bcc45d800525c611b496790aca0af42042369056a4ef181444e48bb9176001493b90bb25c122ee45d82091176019c8d7907fa5ae0012252c4a501c122ee979800520fe03fc45d507f87ce425a45dc00525e622ec108930b000a00d497988bb042241fc02b91ed85da47b2926c46d14b147b612f87070756493283fd08120fe41f402d863501fe097c38392629177001497992d6904b097c8f640e381fe038a252c4a5104a22ea82bd07d00b2415c8405311854e046a987c4d125a54c2e1f390a28ab7156c2e953078c764cc2982c5d5077d4c0e2b1845ca5ff134456a4d2f89e634ba858c46f08da42c2979c069239542ee03490baa5db16ec0d352d98b66174a927c439013d396672b8e590ad948f622383be9f8b0efc2ea83d2806b0194919801102d20bac0b28193247a4b6485d8041000a082401a8fc508da3eac0828a549f8b405c7e2909701fe493a01ad2d9041248cc032801102d20bac91e90bb00860104002803524ca4b8c8094035a02e3f1407c8034a47b019496c90bb24660104008800502ca05a40c982eb25c20194104923d092211b47e29097249f023c02c825f249d4b861f39016a47b03fc1f3923ca5bf002c44852d9a46601040158065000a4b6496f92e1203a405c7d5862923be4644475870525454b8696f800500ca48cc02092d925c24bae23692e381fe2b4a970cfc501f2295296fc06523954b768c392a2a5b3472c96bc3e707fa42b2969d2a30c0a00f4475919107814b3e84b91bb259318ac962c50d257f1b9495dc8e925454abe31483d28a1b016428652ad8c5607b2951c6050ca14a3632183e0a4ef0ff480e524b8c521c141e9924b094d038e02c825f03da4ab40715265a17e4c648f5526387560692926c29b249a07a2927c0df255a07a291ed0171f8a023c84b825f00b200d40708111255605a442b82eb03d1477e223922aa0af18d412f8821a3be42fa01ad017212e415c7e281bf04be016401a808f01c22084955885703d20bac0b4810b0ff947ee8fd901708de42c2911d21d0c6a487e12f91dea40b45dc91651fb88da11ac80f51ed81c24ab40f651df914e21740f651bb8e0a42b28d7c64b07c142ee31e83e081b303643fe50b980c24bca291c6410a45247e3249276922b014c9514911808e42ea44ec62b1139243e31690b8921b0184969490980d6477a483c06b23d921460358850920b070c8dd4903809e1432478c6ef2479239e02992f491c701749b448d580c24d12469c06123f5233e0de920491971e9491147b98f724862447d1a5235d060e0b88182832b05cc0ca419b82e6066a3d8c79d0f61072e0de81ca839f06f40e7418582e206120c3c171030d05fe0b8817e830305c40c0438386420e0a0cec173033906660b98198832f)))) (q (q (ReplayFast.packedGroup 6 0x43b403190550a1a1b9447484d28ebb2444020808b0c0a244420c83e5083a44ec82e90bb11d243b437280611bd607b43ae905492230c64883841920062444848820b04220814868914521da08dc01b862b00ba233c42386e525ea4154031916107ca105c0469124a2c30c64883820521da2444848805d04224514315820b21a2400c01b8237119e211c37292f520aa018c0f68259105b20b4045505d8e0a0fc43284911a0060c6488384190416084410290d1228a43b430382370c564c64423884b23ba1b9443488eb0a1a4154488913b0e0a0414328829907ca0fc41309125228e144490649118832107482e83dd22490c6620c919b0842492c89d891120060414107831921a20944848823722ba2a341f3912486330524925913b1222400c082919b063e083c10490d104a243b418c823705da2a22488c4192336108402092332122466c10790d1007e184c10490ed22c24b5c42a91dd246a4bac0e7822f20f60acc488529787ce37aa925c419233610848b0924b21da4a5c99193250dd60eac98d905500c64754892806103da215c434829723da400c11b930aa637466c99283ab0dd64c6c8a3924b21da4a5c99184190842458402c92f5034a216c07b88a520061e142a1806909da449423c83d6a64b4a5c20c919b084212e298dd2970832466c210931aa64710642108261228e4c6e38684b8a52f174420c524b8412466a8efc059252d42ee1fe870509be400c95188e92472492c85d83d2a2c310648ef91450c4a18a48a391612249477e8ef820921d9477e20c84210c6a477a98cc037046e48d2985c20f21a14bae01e82bb039d417603080650116003c0158045008243448018237246a417442352d780ba0bb40f75297811e03dc41250bb80b642ea925c7050c5211b485dd0552176080486851e58aa2147a8aad1dd11d61942866c46d249542e624281c92006094422f90a1846e408e2238b44a00b00fc30992c10576227e44d8801039d10668a18419224a4284868889f0056010c020907b20060fa426888d1846e488a44fd00500ca208c8a190050832449485090d10c2623448a290d12046227c088803f20f64b0444d8801039e0aec8f2502391a2451486882b32045428e03086351189408e032808b0412107c876913b00c218d46f5803f20aa073c8118846913f01948518855113e082487680610c6a47ac99283d4a147464401f83c1099213440a1907a91a3434485c88d1214542e60158043008241ec80184d1046e42b2468c3f50c52081487680610f1a452485c84c909a2234483d50b9807e181c85683c11122464437288eb03da0a1432850a1a5ae450a811d239214213b41ea4419a00a01948a1841900560114021804121a241ec80184d1046e408c11b90ad23a64512856c4012445408e1f29222883340148a1902320aa0ecc03290ad21da48cc1f284190826451489d86050c561c1432884df11d6400c8c8809321762234868907b03824552856c065011608148838419252d408e8029143019e48cc20c9145215a43348765005a00a400c02090b9224a01a481191450832022a970c1890365408e85c912500d2408c802900300824b84876808b215b0f9485652e1a19a450a90fc48914b142e6848902320aa450c85c80570c6a487c27992dd87d20f52866c2052145408e80290032122450c96e9023217343b410282092199408e1f292d721a2408c8928419228a42e431590baa0470174049806309e618d41ea88a710ba408a96ed005200647b60318784a19713cc1f783d4a00b450c802905523da432a962c0450115432e03180a121964b1411b90d125af082c10790cca58b022c5a192bb808a094294bc7992289488e3099235231a0f02865c3fb08020fa489d90cb228947b61f2900520aa42448a191ed020a44ec209841f224a14848a2805f09e618a401c860507aa227c452919111da0f041df865101520a4c2988b17173606bc5ec51ed87ca018c84891ed21da488c883820b042243448a28037046e181c31588cf108e477404688eb224a42e43285223863e0bb418c8a50a3db02841009222a00b47b407b909122864a5c892852120094a5e05084132276117c91dc44714ad47b607b80a1228647b4290806901160114911d0d104a247de11b8a4aa3db29542978a5ca3cb084488350ad882642b28efd12500d2474a8cdc795228943368519144a197475489250c9887a12d2426c82b1099431600f8142a17700fc303865111d646448ee83bf246a10f411792b0a173104c382913aa16348d41df822f23bd42b689d92bf20a9428e3cc9106847f00fc1e081cf099208fa232c80d1016477437281cf246a07b40f78361056e08841c2881710ee0bea22fc45f0aaa1192850c6e5210a47ac00f9322811b18d403081bf0dca48e484291eb07aa02340a7800aa13718d4030826108d620824a6c03d1299421631a806120bb1b94811d34b03d9407e139901d8c8a46da26fd2dd2101136e26f84daa02713241598140919b017c46640358dee408a001c0350006082410291ec806b000c1048035000a11b480e4fc587220ec2450c039088e128c45b88b5232248e47e240e380b6482c13288a0806b000c102803501c6105c293908520b9038e00182050006019c002901f01c6426c32291a72025427e15684c0a13b08ac2fe509ba34642c284bc11b0051) (ReplayFast.packedGroup 6 0x4d229bad15d228610249604637a0f618dc97e9144a69f14448d352fd84c643b418c8fa5005e415402780fb0146143231bc3191f4a00bc82a804f105e098c87683191f4a083486880350c7200bc82a804f101a202c407919123ba1b9443480fb04be4bd49a781e90baa18d48a482eb039e449430b82b325fa450c31b83e508121984386913aa5fb00d431c84150cc21bac14d83a5066518de18c8fa5005e4b02131c263228a18dc97e534f8c220b0403d930b9092073a31bc3191f4a415407d804f26ea4344018934f101a46448ee86bd229218dc15982bb0c2641ec98c930b259e400a11fc0470c2608fa9bac26304064512985c3191f4a00cc26484e126160f0238ec35b0ccf1c94158463786323e9401880fb009e01ec40691dd0c26073a131c3191f4a098c82a80fb0e062982253cbc909122f82221c07f256623b415ac7032545098e18c8fa520aa03ec02782b504c510fe3039318856b1bac01a864506323e94202803300fe4acc47692a30c52449403a82b487a3025c85e42b58c9e1e4c38d9143081e4722131c6eb06323e9407d81e5009e00d435d8f0f1e264514386865b0406081c89d90d1220e06f401883ab269e2034405880f256646448ee923910d222e435e829d05364524118823504c60ffc30983c1039e0efc26482b3056a110c21f875111161c7433385df0c6e11b41e884a70b3a12f42a7536d8c520fe40188607010519c6338822ca3471e5488351478be6178c3a84f538c0e1894379915526310556016804f1ea500d68a38035228a1bc40aa92b311da4db20aad1a302aa400c18c8fa526e70404042418b805a062a9b6d1a3228e00d48a286252545020e041807ea34700d48a28319080a3e92135c5090a0615b20aac035228a0c647d2840502a904b609681ce82ab0c647d291a3006a45140aa90d10c0e42c48a3862506323e941358080a69710f41df426ba56623b413551a3809a0144027909125b641523a7c04703124ba43a784c90566227c1e04155a1620c647d2815520aa013c0409147006a451431286cda56623b437992a282ab01240e090b10d9a44941d98035228a0c647d2809300de00a408592710326468c040880b0dca17649a584ed02b6055484851a386323e940288053212243b40ad91a2a69701bc07691a704b2192c9a5516388aa458a9b4c8ed256602129b2c2d702794d7695b8650a6974ab4876533b8c0a4682858c31900663e92366c3191f4a00cc8a38035228a189430286cd12234644475826a8d9b00d48a2860506323e9402a80a1228e18947878f130102202c91c83d307aa11c423a846b234100d618c8fa5006a1b3408381012276400c925912500aa2444019933b0836450c9a590b0a6b701ac9a9534b86323e9401989110092011c9a590d120f64d5e30992c0a6770c647d286cd020e44ec0809003006600d4925912512224cec024804721a241ec309934b25820efc8a1843d0ba212ca9a5c3191f4a00cc488805510fd4cee18c8fa50d9a041c89d8033006a492c892891100aa42c604083191f4a1b34083913b0202400c01980352496449448880550126451c406880b2322477437288c521da080c868861321611b3618c8fa50d9a44941f691470d9a449431683191f4a01547878f13006649ac03f847108ea11ac406880b232247743729239118a0f54876820321a2184c98c91a187820efc444c579097a113445588888d9b00d418c8fa5249644ec366800100a2014c84890ed22ba450c2048085101a46448ee91a1249644ec18c8fa522ba450c20481c300de0ecc99c933b200641ec04993568d9b451c18c8fa50d9a41ec017807b10161b9446290ed101a47748d0933b8c264bac97ec207220d1b3601a924b22760c647d292fd00661b3297ec31907fe3e92366d147006a492c89d806f07660c647d2807f101a202c40791910dca21a446290ed03864bf48018093008e1b34014811121214bf699c91a184064342366c149228e231487681c3006a01bc31e83b30126011c36691b700520aac1038317234203ca462c62f11891b360239147006a492c89d86f704b20a641178189252100d68a383191f4a415401a91070d9a1b94367820721d91b3601a91070d9a0c647d280fb009e466e405807a8d9b0c647d28031041a434201ac3191f4a00cc18c8fa501f6451c132804f269e202c91c88fb233644949a580350dea1b328cdc91124151b3e31788e68d7b0af499d4035a28e099418c8fa501f6013c9a7880b101e21a497e80350dca1af497a919b21d900d618c8fa5009e03ec9a791472696203c45c83e50822105489d803522851b3636685db0d9d4d2e8a3846f2696104489d534f863201ec7d2534b86323e9407d804f228e11e489291d300ea01ec876880b0c5e1b94473534980e6474a9a2c43d2687184c1df524b8c7a492a991c62f005a03d4991533b8c22073a99cc6132479213621b8672825b2134096533389a2488a998c5d109714c960cf806b24e14c8e133931b80fe49640f6530b8806450a925c41105d149268ea91d322761054223894d2285466e03a91d2a2c3475489d50bb8c5a0154016846b02064922488c31907da3e9220cc04f08311d762de81ba8833491c90543198832244418c912500d2105c3c243198632441c3ae862921751d7618c91070eba42ee10891448ebb0fac302875d00ce)) (q (ReplayFast.packedGroup 6 0xfdc31a81cb810249141ea418f8c264c620a7ca59149a0374524410b809e20ba06cd2eb10920212048c047028a05d40c7856c806b00d406c90a501224584892810b0c6a43b4103823e82170ca49bf810b216200d406c809122c2449485c90a5019e0c647d28f0f1e26072c8489145047e081c8768081037a203440591dd0dca48e491a91eb07a60f5411a823105ea0bcc0a788190ffa10d43fb423f81b20c647d290b926fe42c4194810b228a400c04981c9006a084c036938483970aec40691dd2322072c83d811106524dfc08590b121720c647d29145047e400a194c61302150aee9bf90b12291072e0e5803501b202448b09125214a4dfc85890b90c720c647d2808110161b9433186e30bc619820e5c1cb006a03640489161224a429415d9107040e43b431a937f021606f485890b9019e0c647d28f0f1e261bac386913b020e01fc93581a5101a202c407846704b60974372886923d60a7411b82350652043417987fd0fee2062194c03501b202448b09125214a0aec883820721da18d49bf90b921620c647d2870d2276041c03f810b1e1e3c4c3098464839700d406c809122c2449485282bb220e081c876863526fe042c85890b906323e941d283290e1a44ec083807f101a202c8ee86e523d607b4175828123ae072a194c03501b202448b09125214a0aec883820721da18d49bf90b121720c647d2808110161b940f68289175d0aee9bf810b039242c401a80d921720c647d282bb0102204443e83ab063e0ca4175938d0425042e01a80d90122458489283191f4a0fb485290d1041a441c18c8fa5006a03640489161224a080c8768635216242e49c4891510160964372923902151b1608380848cc742e406c803504b209cc87681fd8c6a07b2085c8d323d60f540fe909081230c647d28033214a197c1f290b9006a18e406c80cf1e1e3c4c08591250d8a01b403590ed212206fc31a91a3101a202c8c891dd0dca48e446991eb03da42fc1ea88cd220e053c179825904b613dc8a1820d0ffa1b8c20d90d1086a198c89d861311c24ce41e081cf0e66232404846c58216449418c8fa500660f9485c80d90d8a434430991452006024c8d1880b01b2238c01a51a387ca452685c9388a28b4c64080925491c74214076827321d91b16085912506323e9401990a507ca42e406c8203041a4e248769107101618d4372923925ae07b40f783d5212209640fec2eb09da05b2085c3191f4a00cc85283e5217200d431c80d9076601bc20a841103fa469c8a1913b101a202c276919123ba1b942ec92c722924514868810b21221b14801844724920ef483d84c923811b16852820321da070418c8fa5006642e406c8049012600a4088815b20f603cc96082590baa07b2085d0a5041a441c10190ed03820c647d280332172036447182ed0d8a0efc0ab907b088e042c02592832005451618c8fa50066450c1f292c72292429432f865d01b200d43099339039e4b041e09003056641ec26480930ea2011c2fd872322f200a42db81110a3d42e601a90a50c72036418c8fa5009a01440298055212243b4892820322c2104486891a7270e44ec04990b8a14b036401a83191f4a4514026805100a6015484890ed224a19141398257214a469a8a2d14523464e3c89280350c86036403788ff06323e949c0939511d907f618c81fd1f494e56959803303fb01fc0fe810120054e068a2938121a207fc876862b271e449401a864301b201bc47f82b4a727044c158538f86323e9401983191f4a45141fc9389256623b49c79144a72319c41ad538f86323e941fc862905694e36036901e82db067c035816ca7130c640408fa4a703036418c81c9270201b410b538186323e948a29381224a0fe402a938920064e2e018810124aa10fa9c4c319039203649c48034a703072406c8035063201bc9c090032713024c10b938584e603b20fec0d900de07f49c29090a70f407c139816101e54e1696d80d883fb0c640fe8fa4a703451401a864301b201bc47f83191f4a00c40e48101087e087410b884f203e4acc184807f00a24242984c62b0c0e1c1432852e9874616ec3e452e38b661f228b0c06f20b141560178abb24a64a6a131c4ed05d64b8a06cd37f06323e9482a804f00664e0403f880b0dca098c87692f522c24dfc18c8fa520aa013c019938100fe20348ee919101b2098c87685d50c560f048a284c9041a43440e782b302824c640c49002a2c34dfc18c8fa520aa013c019938100fe20348c880d904c643b498493850baa18d431583c1077e44948a284c900e64ba4801844722c14e169bf83191f4a41540278033270201fc40586e504c64bd48765309a20e4dfc18c8fa520aa013c13190ed261242429c1c5f30ea1404e1e09013039d4e0682a831901f63e929bfc3191f4a10148a2840322860ffc89d80350e1a0f94998537d811e07a49bcc0df26eb052c3fe52fd87421f22972c5ed26f518de01784032581036683d83191f4a098c876802f20aa013c97e913b01fa01ec40586e525ea415418c8fa5009e098c876907b005e18dc88392fd227603f403d80d9212220348c885d50c6a18ac89293752289036640585d90dca20340df82ed021a07a406c92e4a5fb41ec18c8fa50c6e441c13190ed005e415402780fb04be4bf403d914510161b9497a81e90c6a0bb489290910822) (q (ReplayFast.packedGroup 6 0x5ec0bb93b384e603ca810c44b204131ae26a82c118d5219e8ee8866a763112c54740e986aa0d2c074935da30a09ea630c309254d263602988c48d9b01449ac40e986860d5412984410d9a26344f280e91b721834377802b02ea05dc91a884b10d224c46d8826510ca0a5a074c5590ad6118c1a1835504a61b344c689e501d2073442588f711e1273613280f7053103a60bd81770896318413280e91bd926364f2898c934703cc8f1498d9bba15ac2ac846311f3112c5a246cd88820d0c1aa82530ad6156402284630d9a37746d2844b047a040454746cd8ab215ac231844106860d54129804b008a00ac0ec88f90d9923d647a937291f308f40ba844b0c1623c46308bf318d223e41308899077e0f0c0938e191afe080c2028e228d9b1bbc022802b1af2182c3668dbd0406374431293b08d9b05ec0bb82610c5e014c0f6885b256603cc0858db088830d0c1aa82530ad605e41a5855902f611044e681c1039200a423183b313461b3411e935d1bba37146de93b704ee1bbc1308dd113c2083c32f8d7907da2752366c3b30ab215ac231835502ea0d2c6ec8f071d821b3413b8e8504c22764056898c8d9b18b401c82010406368477b810107da0154366807e937723d495149a386860d5412989cd02f605e40e080290ab215ac2318175137626249da834306aa094c2ac856b02f605e44e68463038200a40e4844106964d7413b89a2939b11041a1835504a605e42b0834b0ab205ec9dd89e5276609dc0e18029237e464c4e687cf13914ed69dc8dd8a76727940bd8177276a268c783826501d238224d1d3b502f605dc079817902f626840e189a3005127964f293b31bb14eee2b5855908c5279611b823d1ccd26864d0826504be3a224d0c56b0ac215642b38df104c2478a498c17b02ee03ca220c44106860d54129893102f205ec4d08239047a36e40e089e500514eae23693aa9ae7197c21349e5847a15642b584631b7a0d541a5918504ea36c44f2825f0d0627624f2cdbd06aa0d0c1a5855904ea36c412f919313c9270692c807e93430d0c1aa8253126211042ac856b08c646144d049bb82f205ec4dd89bd005126fe222844b1b9126861aa8179069605ec0bb8275276a268c01489bf134235cc4dd49a382ee27044de89a31ae703742258db093671b8c4c3d18504e911060bc817b088200a41a1835504a607047338dd9046e05d44c3856b0ab2118c4dd80a9125d11061a1835504a624c47428dd90d7605ec0bb83b31d8200e431a80610882399c11b8613246a26cc42344419d0a0ecc76080610c6a00e40bd817708823bdc1078da102020fb403f880b13671b9497a92f088833a141d98ec100c218d401c8d7306aa05bc0ba834b07d618149dd8899114a0f041df908107a60f542bc8441097a169444288b10902033c12f8275131a02b44d953bb80c218d40bd817710b61434978c1ed25e23822498c56b02f215640bd81c300520ecc23189311bb23b0401c93bb1cce08041018da11dee040420293bd80aa110e3148442a77705d411b93ba926315642b5846307664d7411c860d137a24c46e2803f277a374437e862907d6455446753bd8ab215ac2318239137a24c422293bd1b9124c60ba8239131202a449853bd8e1a1bfc4e24931847224c29aec3b302ea4d7411e93bb937a26249dcc0a912614d766e28db90c1608041018d791ba200cc20280550dfa18a49ae53b79bba3764300834306aa094c0bc834b02f636f413b8261276a08e46dc81c100520ecc6e2806107d622729dac17902f626cc4d88028a76708e46dc53b1805601146bc84050ca223b49d7d2b3275b05ec0bb810b01d636c29d5d1851b61232e2c7837911954ea60568184a74f1a4434e85fca74b12242b980ad030a1fdc9ca464d83ee19329d1c7ab274319bc2b6539f838a070c13a539d82b6057c014539b8a42149425f8544a73312fc29c84e4a4930b749245397876a116a9cac57321214e4e34d868f0bf94e3e39f87450bf94e262f685e10ea14e1e2bb9384817b02f40c8538586ce029c0c253839f0a0fb4885532f8e164cba9c0c3e707fe3da29bfc66b08754dee1bf87b6a5070f442b644658afe119485250938b2e424a924c61f03c509f62db87c884f309f41a48278a48b12f444351d78db2468e1d091bea29322ac42151438542067289dc589232544961b99192a20f21c416250ed8b6e4852868c7b7232642fe30d93830d6542e63949392a16303740ce50a58d0615fc3d8509386fe464a19cc33904620b12848c4310899421e30d932ea0f7028413b827d043e4ac412087ff8392085a2efc7ff0bbd400e3b187691f4b1a7c34985fc9e8f193c3894f138b120df42d9839d23261f248df86971e2523061be8f4690132024460419d870e16a40a8875b033a0bec7a4c87910813d1e2c488e29e2719040a34f0f90762302679c4bf0a3933763e78cf319ba34dc69a875902a21ce4849491588621202471c6a3232523868e18480919319043b6487d8c8e4a72424c349049d20be96a864126f5206626c856c90230a8444042b9857209020c3c127030d1fde45588368e67191c9284663887615b2232c91711561132194c6b90c3e078c3a6804b0e46139218cc1f304e90bd603991ca8577209c421423f847e0aec030805f1e8d0aee11f8f5f00ba3d2211fc05100a60154843423580a6) (ReplayFast.packedGroup 6 0x398c69493e527e2407c9fa93f7901a464484053f1805a18a402a926b2716500a71ecd290f2603a43758e3d27e24fdc9b95403800a11b4a00d1851bd9407e327856b0ac215642b38e5927163d4c029804f00a23b1473a8df91c6a407c184821ca6e74f9401693731d6a4d4e3149352a7ef34a407487931c7a4fc49fb8ed126e74dcc84053ffa7163d4c029804f1dda39f49da8e00a7ef03a43c98d291c7a4fc432793f70e314ff6052800aa7f717cc35b53f9805a4fe447588ed23224acc84088f902ca38e29fcc2712546188c31393dd1e314fde37593e527e60ecc01686690c864fd440692b3232223b49fc81c10c3a4fdc2fe908125464ddc3138edf0e423b8a9fcd08100094fde0bc817b038200a402590811c414fd6016815500fe014c02881651c5e4ed46f353f3846e10fc9c5884b009e0144434829904b205944988de6a7e34f943758dcd1b924fa41d993eb1b72181c01893ed101a4acc8c891dd11da073c9848dbd03861bac1598db90062181c1a18559078209c495184c90e72377431186271bbe19a49ec93ef828e1ae29f6c07f00a24fb29f5d3e9076605e40bd81c10c3a00a4015804b1b664fac47c93ed82ca36da9f5c80d25664644476937704e24a8c6ef8ddd0c4e18ac3348de31b7a1c8492d53e99b8a18a402a803313754f9608381011b9138f63758d290f2603a43858e3d25364f929f3cdb91b8a4db602a936ca7cb37347768eb9005a0404312935380aa26ee4dd807e9c7b03a438586eb1a521e4c0bd93e51b9a3bb401681010c4a4a8c47692b302aa23e470093531c794f96074870b062f4614207835506860d2c1a8827b27be2a744d0864b236e46bc841850f062e07fc197824d158a4f8e1408a8ca7bf03ec0808db09a531e4c6cc929b1a524f8c32787189a5334a49f18da50de61e4c6cc8d7927ca4f7c6ca53e5881e46146d28355069635ec13d8265197d34a69f187931b32193c94d8d911b4a35e42b585591b2a1174213844708d634a2071c08f01ee11e407153e381d219a46bc80390c0a1e4c6cc83550686156438193df1b2a4ebc3858d910c524a8c47588e92322477437283c1077e10fc264843d1b0a187435986af0f6e4f8c39091690ea14f8e314856106961f2436f80f10c8a09646c4806103d94f863e486dea7bf1c0c840919111d64a8c31186270c5236b46c893dd8a1e469a9edc50f24fd4f666f18e6f27163d4c029804f1e323a449da8e12a7af01541ea414585ba05129eac66924b54f4e1a18175069605dc9e8c3b1036100260bc81750ab2159c09f800902794f3e30d877482cb05e40bb851102c94f362e88544917322e43db53cb8e1e19829a8c17902f64d429d6c5eb0d6d4dce44d881526e542b60ea86b2a0471854387841b0cc1273638486608e031edc35a444182f205dc0b240e9888200ac1a1835504a615ac2ac80e91bb2118c3808da1008a010c4f28e671c4e27349d690231dae107c20e8ef71dd6134485653ada7623b0407b93ad151a0fa49e1d29b1dd54eb67608ed707ce11b463d49cd81d20d0c1aa825308821c046d0804513ca15642b584631bb227348c28e0901ee41642098a8f088e3b5a4e6c0e908821c046d080451cce27946ec8f07031e212c43493ad1dee1bcc4e693b1a30a38229d6c0e908821c046d080451cce376401589e50086389c480818f2446213c26888991dd64ce48ffd29b1dad1c068c280e906860d541298441005637649d68e6700961c0477b84050c0a389c704804f02aa4154406880b25663bac8c886e511da42042868ed71d0a47fc26953af881e41628ffc6270c523c44760850f081e46ba380c70107ca0fb48e98ec08e034eb47338701101a202c8c886e5276247fc76093af25e305ec0bb863511ce4bc28ffd3c323fe00d4101820d1d0a49a475253c39c4e05d42ac85671dd613944a684d1088e3b5c2088c7d015a301a9d8c053275f080c742470182021c0447c807f1dd6391402a915d1d814eb6080818f109e4acc9d78ef7275a4f0c76053af831e213c9598101080a055403f8f531c12014c783893104e63a129d6c18f109e2264959890102aa4ce4704924b1dad23e6028807a8e034dcc08583f7081210347048ec11dae492c77b44a9811e03dc05940e986860d54129844101d212a447c8700a53705d40bb8c6a91f315642b58463047a23e2635c5d103651c06015856b0ab235e4022804308c627946dc8db30e023744635929b137e2d1294dc639083e1c3445c4c6b9b6636e41a1855906a2159c6ef82e709d231aa45cc6170cc11c0630586fd119e213c8ee889911d6402c94d8dc91b9a107482c8dc507d618a432844a981d2110401593b1279a37142548dd10c021c049e593af109d1c06015804b1b6622e46e481070e0122e632191c9081e373494d889b102a4eb2380c4051b92402c2e0c89b102a0212254c0e927624f346e28643088200ac8ea8dc90e02041c4df860b07fe0efc44a88b90952472420a85c11b994f369d88441230a36c41f6802b01f64f1c6e8805500fe203440591dd0dca4f341018dbd0c6a4bd29e6cdb90c1a4f2e4f292351b714ec61a1835504a64ec29e4d1851c094f1e02a86fd0c020fe43148082a76304042b5855908c608f49d853c587ca102c8b08ebca76737e49d98e74a787015403d53c188063ae29dfc3ab18e94ede99a83bea76b))))) (q (q (q (ReplayFast.packedGroup 6 0x23460b2891f1b3a2a2c15f88d1062e37447028efb1c4629cc8dc8e8094e7023c027802d037e4c8c462840310aa3b9c3fe83dd021a3902468ce230ab2159c20784e51ba20f942078ee709a22344732810102ea0214406880f232221a44a68c63015a29ca631c17b02f20ecc0e080291df648a44988e0504ca075463152299df6096437a829891a300b44684a8b82ca247c15f835506963af49ae8a8aa04705e40ba804b26c931866308e409517059448f8d9d057e3bec6e8817b02ee0fb407180f31c09247e15f80e906aa0d0c1a5870f123e09345458da50406362413b8261041a34a2552cdbd1d1239d40718df095170afc8c293df06aa0d2c13d817b02f20d0c48f824d038207541018029134224da4d9c2771261247e0bd81771366247c07593de923f0afc1aa834b26ba0afc07489b3123e2a9438789311516408c4d08a9d23a64cc49de502386860d2c9144a8b81d21c3c5454aa581d21c3c2b583550696467c8c2827b27be2a94545d02327322a2c1428acaa7330a041448a94a0472a148118aa6954b4f7c1aa834b04f603a43878343154a2684914c20707612a9655287ef154d247e074870f0686156435a891f0f6d408e1478a9a923f05ec0bb80eb123d29a6316926a923f408c208841b057e0d2c2b080e90e1e46fc0bd81790c2a1acc2fa85f7005217ac2f985590ace29a43b79307123e14741868213009607649cc875094d3408c20885670836158428d82bf13664f7c1aa834b04f646fc0ba93d3040e26845518aab150a29a454f8757015a378a811c0e90e1e185435985eb0cc126ce15f80e9136635e2059d229016526ce6d28355069626cc1018277041a1c3c1018d8904c234a66c6834306960ec437a83ab196126ce6d2870f13661c3c6c28237040e36341a1834b07621bd49df49b39b0a08dc6d283550696362413b82610dea319a40ec6e703d90afe07486690e160afc6948615265e10f48118203136635e46c28237031e00dc425881d09524ed46bd49b381d219a438586150d62408c101863926e626cc1f288b8a77b0fb49e048b98686156445c5373806200b46dc49b39366015407486690e1618549979023040610f40bd817726e6106c07593df00fe2034405919124720efc1de85d50c264f5c2948e62a6e703a43858615245926ce0748615265e10f4334870b23aa18e46e2937311360efc3098e57040626ca9b9c101102a4dcc0aa89311bf134a607482bf02ca37446ce802d020234a4732818f0c26213c95990db228a05540298e05276a3a0286dc3e507da416475e4d299b3a1c2c30e8d29277a188c321864521b63a0403f880b230a42b29dec6690e1626cc9de804f276a38129dec61d265e10f4334870b0ac20d2c03f880d1016464491c83bf0baa183c77f92491c46253477393af1d7a4f5c27686df0dc61f240f991d8a493012c92450ad8dca239c7024e3da71e1eda15fc0e902ca0d541a1824d1c7a42b46e8822f0cd21c2c30e8d29057e040401681c106aa0d2c9de864127c23af48e393e7230a09d40ff83ab1d414f8632083b3234e17f43b086dea77b3b9c38586690ac20d2c78184411d7a190c9f0444180aa491c8e842bf820200b49d78ebd00aa4ef431193510c8219140258f031d02388c15f807f1c82202c220923909da4f5a9ded3af1d7a4ef49f3c055020200b403f91c7101e09644348294a77b05d40bb83a50ba206d28e3c70b265142b6074834306aa0934101870b0cd2408e31c89b386aa0d2c4d94e3d82ca03a41a18355049a38f46ce501f83aa00a271ece3d1b3208347a9c7971b1938f631c90229a530f9482c8d29245a3672694c3e507da48b475e4cbd87ca416420288ee91eb10141fe8d9491df0fac6c8416582ca0f9420283eb080236446cc83b30ea61df46d6431786aa0d2c0bd817701e6471c17441658f2634a47a98317203e00b408090ad02ca4ef447a4165a15a34a43c98f53062e407c0808e3d197a4f744778815230a059265ec3b306aa15841a5817b02ee103c3a991c90f9a192c13b80f3134217446608cbd0fba32fa0abce0b1c523924481810d1d12055c17591b6a7bb09c47765353809e014470090831bcd0596016815500fe380402881651bcd23d676288f504e142b63c98f53062e42b40748e3d26a54f663728902a6e700b40aa807f1bf2014c1398e74a6a719a430e81c10ac20d2c94d8eb90766190c2fe91a70dbe1d843e4531d887a4c72856cd290f263d4c18b901f020200b49de501f81d219d46e6803326a637749d790ad203e37143148055248e4f5a9a9c0e90de642b49f5501f806612149d790ad1b8a01543148d6b02de49ac03f85a5101a46148c88db108e64cea18bc7031ea634a43c9864f062e00b40809353203e4dcc9ff8e62a6e7103c8dc8216862f373418b93e7215b46149ef4317a75e0c5a7a9cd290f2603a49f28f531b9a372438293e927d636e4303803127da4acc47686510c46189c9ee93d89ea734a47a9870326e53d4e2b5855902f605e47a9845d01d218740e08e3d076600a49f8866921594fce12c8930a7e31e4c69493e51ea64fc4382817b02f207041d980290ad6156422e8e3d02ea2ef458d81d5015a2d3a9f8ced11db61bcc9fc4f539a524f943c993f1203e500c21f8f5327fe213c9f992b30e0a4fd476d5403800a1c14a018e6b0c4a137aa01c0050f26) (ReplayFast.packedGroup 6 0x186c17384e90e021c2c9c991bf203e472494d81b107620814197918504ee26840b1876f186233042908cdca03f03a430a85e102ea05dc0d98eb981e647242e889dc998737441f58dc48e0303a430d834306aa02945078045049a156438049dd93ba0fac2008eb893bb277475e4ad78bce17a401449ff875627fa507c08b014927ae06a8db093bb0fa477349d98152288a4ebd18d077d26ce21f860722a92536236894881e70294079834302ea0d2c0bb820527a1128e6e48237000903ce8c280f282a715ac2b085590ace371411b8e5881e70d5425180f301d20d2c13a894d02a6268415f88d1134610fc42788992101268e702825f1d012346729825f1bd90afe334932682a725341a5835504ea0d0c251824d02ea054c4d8898b015a48dc4eb415381e62534082834b06aa09d40a980a50ad605e42ac817b08ba0afc4688028929b0d2c1aa827502a603cc0528dc51b7a36c407f825f076605e40bd88d1126a00a2468c56b0ab2117454f8aa1090e022454e415381e60d541a5918504ea054c6de8db101fe11b492b415386aa46142b5834309460934079855907ce117485081051ca6054c6f6863508da023c12f936a916f11b46f648b595a229b40568a8c91430d541a589b2894703cc05280e90ad60d540bc834b0ab205ec0e0804508ba4d4401482bf230a09d42518105116a268499486eb0e1222dc7408df107e211b402d88a0916f18d412f83e709be381245ac44713b1128e6de8db108da097c4ee42bf876637140828447128d05960e08045005103ce6e480f301ee46146fe40f3a30a39e46e480a506aa05e41a1834b02f609d46fe825f126e24d40148045049a001411b8a84814b0d541a5817b02ee0afc46884a31b2a3ad49f288b51db6029413b8e7901e609846fe84791541029615f84a31b2a234475a805500663724052800507da184c8a240a5857e05944688203014922d6074866902ca0afc46880a50e1218e437183550696261c0748165057e2344052835506864c8c40dc203049912a631a926a894712a401984a311a2206c22393ab1b89206e25488d1103637141f982bf27ca128c21e80e902ca029430a83430ab249ac311862d0c6a18c46ee8dbd1bc619a438481c30d5e25240a3481b888e128a254c4a3088e35e2251c0e902ca0afc46880a50ad615642548d791036361422e84a3267a1c240e0817902f61c1c511901e894736441f38039020a05ec0bb8da50dee11ac31680e3094635ec45b88b501e6464447d825915ae0efa40dc4a906860d540e4824d1af208dc08288d11b22206c6d2846b1521206e1a18355039209340748165057e234499180a489530ffc15f93e511a212a46e28055006601fc4069191077e17549d5926a895300b448f82bf02ca234405280e90ad60d541a185610ab2159c254824d1cb242ec99844a9929a00b415f93e501d2059446880a50ad6156422e89eb0406083473a8e9500a601fc406880b101e206c3728869095223144d149eb857e00b49f28055248e01542b582bf0ab211744a6802d27ca059446880a501d2283c03f90bb101a203c40d88690952268e10181c102f205ec4d186690e1218e499e86e303aa074c12c802913d60c9c14a49a38ad60d542b0834b0ab2159c0bd817704ee268a251c6f708d6128a507c203041a39c490e91851be925364a6880b0dca203411b82bf27ca03a40b288d1014a283c91d8cc2a66339ac991d237267948ee85d9191045e00b42b585610ab2159c22e933d077e1754935846d245346148f14cc3846e08bc2b585591cae117499e8c059d8a23141018e74941f0afc0b288d1014a01540298e750406395a4a6c2bf27ca0212052c56b02f205d42ac817b1ba236747698ebd005a4f941f98055088e253411b8e65038211742138c05141e284405280290096388c99b8121a3221ff409083bc929b37446ce8ed31d7a4f94223805507e600b403f880d103612a49e448d1857e05944688d9d27ca3b4c6e8856b0ab2117491d491f87fe247a468c8d1040e2532539c40307fe3b424a6c2bf23a610541a1834b076215642b085d3036b05d40bb81b491a3234448082bf11a20ecc2b58559129a1174539494d929a362415f8d9511a20d541a582771b4a098437b8cb59b2a35e42b5855908ba111c65a865f1985253615f93e511a20ecc2b58559129a36f4029922908ba00cc03f880b0dca23145398ddca4db01fc92c88c4a453253415f83ff1b91253646889011299318e1ff8e788147014c05188c495170ffc76d4a7381d218541aa8179068605ec539494d857e4f9446880e90c2a0ecc2b5835502f20d0c2ac817b08ba2534539c6690e121acc12681c1203d253601683b302f205ec47f81c10052012c539805300fe203440591910dca231476d8e29088e253497b8eec94e723fc0bd817907660704014804b0c7a39e470c8447010a20348c8894d24da39f247fc02d11fe39e4729891f831e463499c48ff805a014c03f880d1016477437288c5031e39aa468c2bf02ca37446ce8ed31d02014c080802d088e0ffc03f880d1016464437283bf0baa239c0f693f31c090afe0b282bf123e374477d8d9d005a040454588d114e63a0402988c510aa216c8ee92b300fe0f9418b8e0511fe4d44025818f1cc929ce1d9817902f6070c3258029009639940c7884f25664f2447fc8ff02a9)) (q (ReplayFast.packedGroup 6 0x12142b58559014211842238ae0829703e4242856b0ab202842308355068605d40a5800904a601d45488ec082970ffc04780f9009e3a140a58e45005a05546e6c80b04be037a0a5ce85005a013c6e68155101a202c8c88e3d0dca07bc175814a9c7b175491e4dcd87e6102c2048ec11dee4574775414b901648e40bc8177243a3b04039816281bf06fc40f86e503d2037c0a5800a953f097c54f4a9188da2a426dcc5af033524c603789309b670fcc9e24d798c02194257dc06323092b266bc8ac90fb62bea6bcc7d90fe62b3a699c06d04ee03ba661cedb118a39e265acec51c923a245078eec99131584635c34b237d30ce70283f11bf130c657c846f08da3b12615c46f1bb92a465388a91015a2b8257cc56b0ac215642b38dfd23c611ac6fc48d388da268c5af486787e24332412c17502ee06c2380c17502ee06ca290c867053110fe7428e451d823a9476b863507e64be20e6c0090e0235ec0368d8900d6360421f81cd041a36341768d79104a368411e834306aa094c1a8834b062603cc54441cd80121c046bd806d104a01346d08d7900de36446c486351b0a073442386e50a41209641288d30dea3692469c669087e18e441286eb0c2a00243808d7b00d636040368d8900de3644079801b003a0d541a1855911a6083412686b10cc20f9446a81471b59234e33486390c2a01b4990821315f208bc0358d8100de36440368d891b1a234c42b886904b24c7a57cc01d003619a400683430ab21ac471e81e2904b10fc00487011af601bc6c8806d1b1218d40358d811af203cc026856106960d442b38af9046e36141068d8d06260bb46158709104a366428e84f319f930ae6c48da504c2498a57cc43f00121c046bd806b1b0201b46c4806f1b2203cc02685610ace20a46d28709104a366428e84f315f1209621f8aed07ca106c412482984c220a44624aed8c2a273631c89cc904b365421f80090e0235ec0368d8900de36446bc80f30ad6156484d8da50e1211742238ae4887f00243808d7b01e635e421f825915d910fe6bd806d1b3a086c6bd806d1b1201340378d910c6a07b442b8869104a368442a91dd087e361430e800d02ea05dc615822f26c6078a615cd7b00da3624026806f1b2218d40f6885710d21c0c14c4aed82ee03ba380c0090e02364403a8d8904be0d2c067835504ea35e4079834315da094c6d0823d15092bb657680090e02364403a8d8904be0d2c067835504ea03cc61587090e1e36946ca846f154130ae3808d9115da18f400480751b12097c1a580cf06aa09d461583e508224ca46ca8cb50dee3692615caed0c2a1c046c8863d0cc12bb600487011b2201d46c4825f0696033c1aa82751af203cc026817502ee3674315850d10ae21a44128da115da219643281a495db1bac3798da50c864ca2412c23d0dfa0a62380c7011b324a6c079924d1b291c0629383c501e600242b085670e0236240388d810a3a13cc4128aed1b29209600487011b1201c46c084f30a4e15842b383c50a3a35e41aa834302ee209412c82651b4a24341298da1047a30ac06e8c88921b19148e348258e02362441281f50011209600480711b0213cc29385610ace0f1428e80f315451c061e280cf0012079403b834b06aa09d431a8d79011e03cc02692f5104a216c2368479114a36546d283e907aa4b9c2768dad0c821c046ce878d1b5247d43ca8d8c8e031904386932920423682079c0f30e0203dc07d8d788e0303cc004800d0e0235e46d893e500de01b40358dc51b7a36dc55b8dc1253637341fb890c956f05d40bb89d7141e31ac6e64a0f89e608d24ebc17902ea00bc9b993651b651c060798009009a05d40bb8105020236546bd806f00da01ac6c88d891b0218d40d985d11b3213cc38088a710ba1482380cd890c6a4b72290c17703da096407740f38012019403480630a421c0494d80f31b8a03dc6fc47018e0236c40828dfc8e0303dc07f8dc88a4336dc07b8de681e70024031852102ea05dc0d8834b068613cc1d8800900ca15842b380690a3a03ca290cdcd01ee3802079c34b0012018c1aa806704ea0d0c5b18283156e2d2a052c0a51866035c62540a581a62d8a004c0f3014a148420e80e9011215ac1aa834302ea0d2c2ac856702ee06c40d984b1233e0ec41058009066209342728c308a4302941a183550a4209340ea808a8a4302949628701014a03cc4eb8521141e47dc2b585610ab2159c94d8e6308020fa473291d51cb1283e0bc856702f64a6c8b28a8d008608dc8d58e1725fe398a4ebc7010a4210f407b8a0f280200fc30989d7031d283e38080f701e64a6c8c28e0108020fa470291d51bf11c0629080a501e636e494d8dcd0e02283c01f8613087a0efc44d8801246a0a44045929b1b9a05d42b38177008636cc8d581b309a212bc699470181e6330c3808a54998705dc4988db1198633768ab8a9c99874a6c6e68a0f88020fa46e891d51b891c0605283550696283c13d8277062e1c02507c0a506aa0d2c8c2905904ea1c061048cc28a4303cc074834306aa02945078045049a1484997817902ea0d2c0bb929b036206cc1d88211040a0cbc13b8163126226843808b5a9863434435a4701814a27742b085671d72191c28f92f28a4303a405280f3141e010c0228013002a0d540bc834302ea15841a5855906a2159c0bb85e50bc2) (q (ReplayFast.packedGroup 6 0xfb42028ebc8d9f37b49058e6a829711e49354103801201e403a821706960024037835500ea09d4039804d001a03cc03c80890436040c13f814b0d9e382c70292771be11b3e49e880b25661b94476898b12061b3c77d498b9d0209c4744427f8cd2190c38586e2829710140a584051c09040e03c800900ea086c1a5806f06aa09d4039804d01e6040c13f8e05081637f213fc14b081638e46e48e79005a023c13f414b9ba2390474089a3005a023c0a5410380de01cc03a804d131637447208e051d02268c081498b801a013403a807300de27944c589a1154229ec6f88e0b1b6200b40514a7b927a11bc40593d91d1127966fe8e391b9239e449e802d011e37324c5c01b011219a430e801d0c8617f4037807300ea0134382898b1be2379c6d8862b005a01fc40592b30dca23b495e86511c26180c3908e0e931701d4026800d127a203440591910dca14348408dbc927b01fc0aa89d68f031e04769491188ae49ca3c0c3e71d791ad60bc817b15ad03e61a185590d6a1acc30d87b681d305e40bd85f50bee00a2057c6410dc5022607c80891dae03a46d084131d82107c77b8629083a3bac1f2817902ee02bc4489239119a1e047228f110f320194752830d02c502be07c80891dae03a46d0841d1dd602bc7338613007e0f940bc817507824b042648e27028b010c09f40e982ea05dc0748eeb036602242e88ed681d305147608055015e399c01f80f907ca020407c8079028a149c2148ec1015e399c309803f07ca0d0c2ac880d1016464491c93130782474478584c91e22185c0744145815e399c01f80f907ca051404089111c4e02bc73380f90c2600fc1f28175101a46448ee90129223022476b80f908223bdc2078eeb07ca41540a2c04d009e4ec2074c721122102be057800d009203a2057c0f907ca022476b81451dee107c20d84111b423bac760803300aa080c0408e85101602bc37292f09223464c3a5414581f2022476b81451b421074775820b0f323a920a2c605038203e41f280891dae05e40ba817b0066244476083b3081e00a4775804d20aa389c040880d23220f0498984c9028a3c2a488c0f900f2193c1e289110851047e12c811e825b1844160812c84ff097c0a5c0df2335047e37281ec820700b40aa808f01be202a07cc0f9023e019c6d0803300da382407d80751d82040c026800d06aa0d0c0ba817b00fe20348c891dd0296175431483bf1dee10f41018e67049e48d406589e4829703e408f80751d8201b4704810300ce368407d8033009a01fc405923924163c1c95988ed00e239140448ed7119a3bac2e884b901123b5c375870d25463bda08fc10301f2047c6d080330296022476b8e851b423b0405793c282973a1408f8da1020603e41aa834b00de382413a825f01f62a72057c04d0c6a283c722806b015e3822090c9c111cd047e742810301f2022476b83550ac20d2c2b3806300d2019494d8e0904ea3b047228eeb0a3a097c2798cba8207040c6d0840507da00cc77b8ec1023e399c30980f9003a00344a28e851cce01cc722806f1c1201341aa8343049e03ec12f81211bb2023c98c80df108d048607c800d02ea05ec061411f81f201cc722801d001a2514742806f1c1201340a5810b84be0bb4085925903d1040e07c80691d820fa453d40f981123b5c0908ef701f210049e140f9820637640908ef701f24614704808f0c0a00e42ac856b08c60d541a1817504fe368407a88b514da24f412a804b03be389c5578127023e0f0402792de84ff03e42ac856b0206118c6ec80891dae0d541a181750ace4a6c02180451dd61394713825509a2301c69580ad18f903e68c281031bb2048477b835502f20d0c0bd8e0913160fac2028ec11b420ecc82c802901f2095413f498b820637640bc817b22ca03d40458da084ff38240e18e8506aa05d41a58f0704fe099c49a898b014e26c253dceeb122302248ff410382423bdc3028a7b1d8241647838103005601046d0840512220efc21e8afa9223189430289108207048477b8a7b1d8241647838625076618140bc817502f64d44061894500520ba41178e8503823824733805904ce00fc0814eb98dce48d271ec03f2686226c400923494f7048477b83eb15f610f40908ef714f61e146d04a7b8c0a00cc53d83be95f70d541a1817502f603140648049049d29ee01980551136205403f80fb276104860448ed702f205d40bd81771c7a475457d8ec11b42015407483ed0066461470484791e0e1c3425a843d01f624f403f916514da29ec406804701b604847134e3d81123b5c57d8da123aa3b041f6918515a603ec7044afb86aa0d0c0ba817b041e00241278a918082030a4a2c17902f6070c03a8028923f0104062481d8c2600fc92a92348207207491a4089820602246ec848506aa0d0c127843f8ad605d42ac845b0191052e1068ea4820702246ec8049090a15642b5845b24e5022605080891c12052c08189451d09052e0a583ff1b41040e48f814b1b42040c0448e09090a02845488ef701d2014c0f2806f00d6083421f4a9182963684081802d00a64fdc03f494580da03a248fce6702963684016891e82cb014c03f414b81122bec70440f982f205ec0b24089890a15ac2ac80a108c205e40bd80f902963684548846f08da3c1c76083b30c8601a48e48447011225140144a9181f2) (ReplayFast.packedGroup 6 0x38b40e782b30e724f3c71540dba546189c2ee827123ba18141e084c90c960ecc0449377111a048c0e782b301b602241a185591dde4f742218ef2824739ac7378e6d0cd21c8430d925a81b7477426486050c960ecc04483430ab2073c06c82b3024e048c06d8ea91d5a3ac4221c66927dd036e06d8e1327b6383a06dc17502ee2c0c02787fd01b62c4a1f1c17724e1096e083808501c605540248047002600cc08f92b311da096c1f192b311da20348c883b30112262c70c87050cd2190c9bb92a31d1a189c30d8e910e4217f21f1d2b311da4c2212dce530c0a1c14315865082ab00cc08f83b3128a055421e810704b60f8c03f880d232248aa1f1c17902f6013402980290382394a12dc11f076625140b7c0790ffd055693980e2823f038c0aa803300f202240ba817b02de047c062891101860974117824b1136096c03e425d887a239a08fc16f020e047c406807f009a097208fc107014202242b581750ac215642b3817b23224774915843d019608bc12588cf023e396214cc24b018505be00683e302de10f414c919111cd0f8e024800d014215ac2b085590ace08bc14c919123ba233c72c811f01f6500214cc7cb04bb05ec0bb805500a6013c9d9416f82ea032208fc60502de0154314807f24d6202c959923911da0f5408f87a10f4635bc0de87f884b72004467415581c60554044856b0ac215642b380fb020e096c12e91e31db6040c488425d8c520154050816f02ee00cc138860511d623a48c89239077e0f4c1ea843d08ea11c4939933b001a49c46b6425b811205d47628eb508ae2444064802b009208bc72b827123c2233a0aac0e30066055476281fba6d209c20aac0a102de0154314926b00fe203440592b3232248e447683d504e235d408fc5a50c52181482e83bf08624682081c00d2309038e00480f3009a040c071806d023e24f40aa8dbd005a01fc95988ed1315055600480e300da047c081893d02aa00cc004804d01e601fc40586e5255a0984004804d0c5603cc03f880b0dca07bc1759239069601ac2b08ec51c9223541ea8f1909da46fc3b84155801201340798dd11d023bec016926c823f040c49e80e302aa0224334800900d601b4081804d01e6047c0fd8dc51cea38d4016807f10161b9495692bd04b202bc76641fb81e60024026810301c601b403580890cd205540fd811f001a18a42218db71b7a4be455b8dc0823f3af46e88e811c8200b431a88d500fe3c0c405811f015d07ee0aa80890cd20024071806b00da040c0fd825b04ba3af47408e4111aa02bc781425d8206038c0fd8009009a03cc977810301c605540fd825b011219a4004806b00da4ca4057825d1cea38d495e8ecc84bb0024071806b00da0134079825d0e0a39e471c88d51dc5096e004806b00da013412c825b1d7a39d475a83e32559096e004804d01e6096c6e88e81005a18d498d425b80120134079807902ea096c1f192ad1b7a38bc9c58705005a394c4a88a7500fe086c405880f204621a470c8299021a4ff21f1c0f302ea05dc42b886903621c141d2829a84b7372473c802d13824ab20fdcdb31da60fe475a4155811219a400480e300d601b4081804d01e61c2c1f1846702aa07ec12c83ed01e60024026810301c601b403586eb02aa11a46e88dbd04b618a495687210dca377c47486030ca111a637580090206013407980790ad605d42ac802d00fe203c434845d084e2b4453680ad0531119e00480e300da006c00e8079011217f430e821687c7022438586eb0c82097475e8dc51cea38d475a8ecd005a102c4e092bc84bb096c016825d07da3a0472088d51e05097631183f91375096e6e88db71b7a378c1fc88d483f70224385800901c601ac0368103009a0034079815503f600b46e88db71b7a0fe431492f913ae37020fdc0f30012013408180e300da01ac044870b02aa17b4334801b003a05bc1a181750ab205dc1f18d7107da3a047208ed300fe12a431a88d508ce11a44058f030dca48e40a381ed23d60f5412d825d05e6054427b81fa87c717b4044870b0dd619a4004806b00da0134079816f02ea15841a5817707f218a403f926b10164acc372923911da1ba41ea8651180e1f242d286030e4235dc7468e4d1dbe4ab494f84f708ce096c12e82f302a207ee5818b370b060dac1f141559d7a371473a8e351d6a00b4205807f10161b9495e8ecd0f0e1c8476440e3820607ec07181551d79301e334801b003a2b5e1a1855914f7051c2b0834b0f9105566fc8dc5080a055440586e50a1a39d40ff87951d29268e8ab81f51539038e004804d01e6038c1fc89a3088700b422149a38c520fe40b78d6b1b620214406880b232248e41e983d508e611dc23680332675239e30283be81c7002402680f31ba2381401683ed00fe202c37280e31c8201c4740863511cd038e0448e051ba200241f680e31df619a4079804d005a01fc405923903f61874081801d00f2052495c80771e06496c3908eff03fe1e2c75048b783ea1b8a0fdc10300120134079835506964dcc49e807f101a477445b81fb03ea09d245bcebd02a6233c72b41fb801201e410b81fb01e601349b98103127a01fc4059239134618a493588b70d9e4db49c586f31bb922de03c80890cd21b8c375870b26da22dc03e49a3801203cc0269373020624f403f880d23ba39940c78dd0927b)))) (q (q (ReplayFast.packedGroup 6 0x11d423588c51cf238bc20d84f31cf911d602a80f300fe202c004806d083201ac37283c51d1232d46ee8e4925ae106c754820d11fd106631686351d1103e602a80f300fe202c37280090146022457680f9083201b40358cc30dc248e4372805502ee3a24724863523d60f540a88b2888330f14079800902ee047c4d18af915a503e604480a315da0154079807f10161b9430a870f01f2047c0a5c63f0cc1047e1e28aa5134207f207cc00906aa0d2c0bb8d3281b712a4935862d1d11036600680090092011c01580a30112036c301811f0bb2040c10380d900aa052c07c808108ea202c91c86ce81f300340048047005638a407c84191bc9052e7548df50c5a052a23ac475256a213a06cce1d1cae37e474a861301f603623fec80d1016477491c83d30baa18b491a8e6a8dc311ac534411f8146180c31f800d0012022430a86690e12047a301c60301b600340048089014618543fe800d1cea0fb40158e89114218b46f8814b81f6052a301c0db001a028c04481e500a61ffc9de86030dc222844d0882110161b9446281ed0c6a3b12410c02b01011b86387800d0012185433486e08c07036c3ff93bd0112028c30a80790c0610944e647ff81b600340048089014618542ec84690c061ff633487090dc318e408fc6e1023d1f2e31a88208dc319a400980150c6f0d0c2ac8a7b0dbd180e0f2802b001a22842ee8df91bfa426c70545dd80a6079407d807f10161b9491c88c5198648747624469801a002420d84688bb3003400483e508d213de1f683ff1d6911a638784570969036e00680090146022406d80e325ee014c31e8049008e00ac0448a7308d2385c710810700fe2074406880b045e46443729343118a10f499e8e2888d329cc02980490056022455d880d1016464437288c508d2041c27b8637077e398c776843d103a08bc99e44f7809202242ea861303da39ac12c812288d300149ab8ed082ab23140f686331e31048e00980150c2a0d0c2ac86690e121b8453d811f8d5e02fc35840db814600348ea811f01b6028c00680090092011c0918469020e081c0aa446981460034004804901b6047c091802b08d2081c27b8085101a46443cb93571ca913de7318e9d0c26036223ac61325d511c65278127148d11a606d800d001201240238e170c2600ac0ba8085101a46448ee9343246a0c5e21e822f019105be00691d282ab38840028e99200a3b42091c00d25ed047e06d80a3001a002402480470056022470c8e530c26038c73c8107010a20348c892c125ee39f2071c63d0c2a1c3c208866081b7003448080a381b6101406d80e301120ffc769891108063b9c1ff8ed307da3af401983e506aa0d2c006804708d2436c7118efb062e381413d804f00f6028c4058e810bb2192c8d78257210613b417593591c81036e06d803302aa3a040b78ebd023e0034234863500a601fc08190ad1015047e06d81551d02014c071803300f2022408f812300fe3994406861d0496078c8c8821b05ae0b6471193771dfd05be06d81551d02014c0718033011205d40bd816f001a01bc08f81231c0a01fc732880d1016092c8c886e501964bd4233c43d260905be1d980db01c605e40bd816f1cca0704024802882df05bc0aac0db01c605dc0aa83b3128a01d402380491c463994309846901b2119c750805118c111a607d93c888cf036c0718155076625140248e650c2600cc0ba807f103a20341179191077e10f40644155811205d40bd8ebd02aa3994221c24b0092030a0aac05502ee048c00680471c46055407d92711c0905563098055006602240bb807f01b220344058ea12322477491c83c126ee073c2648eff0566186c3a887211e064ae463041238c2600cc044817502f6047c03f881d101a08bc8c8934b0195047e08389111da5036e0198123023e038c04480db02aa0034026806f1222119c73c415581b6048c08f808902aa0c4473c805308864614233cdfd01f62704481444381120c461aa834b130e09fa0aac0db0c0a05520abc911011105568c289a102aa013c0ab829b81f601fa0abc80b25661b9447692ad131505566f8815500a6227206dc123023e0ecc07189450092036c0ab807500f20d540ba834b02ee461413d8257043a0cbc0d8415787662514024804700ea4ed407c815704bb03ec6fe4157811205d422b93af019208bc07d8ded2666380207cc0fb1bc9036e071811f07662514024804700ea048c044936901b6385c710827108ae38a433493b50e163794027881d045e03e206dc11f07662514071804926d201d40e1812301120214406880b2322477437285d904ba4ddc44681570cd24ed414d80051dbe233c30d822f0d661bac06d429b81124ebc7318eef119e186c117932e82af01d41d989450092011c03c83550696461413d8257043a0c240ab425b824e2c3a0abc64b04b601d413893dd1db6055c20784ed235d096e02793531bf905562b585610ab2159c9144123823e038c0198155001a011c024825b020e1c1409193b50c0a4da413892a31cd638a431380d91e323aa4185928104b20c4444a889b10d2200414d91b3039d0c461389377111a3c549ed93dc82471c140838049008e004c09181771136464440a88eb00fe4a8c02780510c4e379c7098311254d048e3828123101a0212091d36923ba18141e084c901124a8c31380db1c2e) (q (ReplayFast.packedGroup 6 0x11a6079820f15422a9c54e848f2536128a233c157001a05d40bd8467045e030a233c08902ae003402682951222018c06cc467011205d40bd80c304960362233c56b0ac215642b38e891db63b1494b91e281b326841aa834b04ee0364208827f108e1b944628cc301fe37c2208c00501fe37b214ac02d011205d40bd81cd1b4a3624462815510aa115c8ee80cb045e092c6c2827f807e184c91a4157805a02240048157008211a40aa41578112002403e8615005a03a49a888b90d5e115c13f407d81121c24387802d00fa002413f811f0082055a13fc0090f0a05520abc343069636446ca8da508d60f9c1038d8d07620eac680407d8112003408f807c82ab36446ca8da51b120f9c84d411f82ea05ec06180f98d4a031203ec02d039a0d2c1a1817502ee08449e8402d80fa00b49de807d005a4a6c27b40d982ee03bc5508c3115f2028e23c8eb4805b01f41f280d9014602241aa834b076618f44a280f9001203cc026807300de09d425489a102ae4a74550825d005a047c76d84091dd9047e1a5835504ea002402680f306a2231442d92b3023e0c4c54c815508de38e41768e9882ab379c1768df4823f002402680f3041a4dcc03d402d93421584550825d12660d2c1a8850f0f9a0c745558a9902aa215442b92ab04fe15ac2b085590ace37748f18e49005a047a13fcaa102ea05dc31786bf10c9097673c8df108de3a220abc089014618f403e83e50c2a4f2a07cc0f9021701bc1f140f981120ecc06c894501460d541a58275095201f41f280a326920ecc06c894513420d2c1aa827500fa0f942b0835101f2318c5398a8b0ea61f3418e83ff1c723b8c17b87bf195503e604480d9122101f606c808901460d540bc834b02f6042c387803300fa0ecc4a28411249609d413f89a113a632fc014804d00e624441a5835504ea26844e880f300fe203440586e5103e1bd42b585610ab2159c6ee8e8923c64df4724407d8112028c06c810b00661c3c03e861502ae0024079801d0036013403f880d1016464437280f900da39d44628ec50cd218e436f86e308ea0964357846703d903e62b0807d0ab215ac2b380890146036408581571b8a00cc0798009009a01fc40691dd031e396440586e501f23012085c07d01b2028c0bb810b04ba3ad408385dd0406395c14a804d009e49c46fc45dd80fa097475a81070216036404480a30c2a0d0c0ba834b02f639d402985dd0382092c10680cb00663a5421e807f101a202c8c886e5077e2314934860f1d8a3b3476486690e1218e43908707075617f41d88a068bbb097403e8e7500a63ad4083810b01b20a5472b45d986aa0d2c9184295806201fc406919102ea05ec2ec881c84bb042c12e83e3076603644a2829500a6013c6f8429586960ecc06c894506aa09d40bd817904ba00a40e080e90216028c044863d26420a5212ec10b014602241d980d9128a0d540ba834b02f60134037825d04ea12a44d082950496032c21e803300fe203440591910dca23ec1df8cc30baa07b46f88e890bae1c1c23786ca895318f499f429584ba12a414a92ef198512a60ba817b1cd600c440e807f045e2034065919126890a560ba817b0dee0a5411780cb087a12a497788c48953394c018933526850a56414881d1ca5042e03e80d90112028c1aa834b001203cc00e84a9246e0a544a2806f021609d492e933d134223fc5508c2b1b610a5606c807d001203cc2549237009a006c00e8089014618546e2802d00fe202c37285dd00da39d44628ec50cd21c2431c82948bbb03cc1aa834b1bf203e47628c3104f64252085c0d900fa002407984a9246e013400e80a306aa0d2c4a2807300de09d4019807f101a08342ee8dbd1b6e36c40858dc08bbb0d441a5831302ee17747178df1088e023c4a18a7d26ea2af22eec6370bba180c6f346379bea180e2238a9e8bbb0d2c1a8831f05da0c4c2238abc8953013400e8eb51b922514039806f005a39e471c89e51bfa042c74c407d806601f214ac6df08ea1aba06dc17502f60a6203ec0d90112036c488807d01b601541e280d901460a5410184a904ba01fc40592390d9e177457c8c3124163b6a2eec05500fe20348c8817502f61ff42ecc22f268a032a254c177083301b4938429586aa0d2c0bb827701de10641e2825d24d62be461885dd1cf101f606d80890146185433487090c720a5435786b1087a115c117824b00fa022422b86390e1219a437182590bb209cc254825d820e09722ecc08908ae10f402a84a9020e39e40fe916f268501f602a807900fa041c03f880d1016464437283bf0baa49ac23686e31bda096413981fd1ca50a5604480db01b20a52254c05510390a560ba817b018a1ab406140db8112028c004801d0036036c33487090c7218dc14a44758cd22b5a14ac0090112028c06d80f900da185431c86690e120154079807f101e21a440586e506aa0d0c358822f049a1b8c12c829503fa08341d58e7081f318e4334870906aa0d2c07c9230823f023c9bc40f98c721c2433488b70011036e07c805501e601fc40592390dca002405180db023e01c423a85d50c5a37748a282030d9d11d602a807f101648e42b585610ab2159c93583d508ea478c724846d09e63b6c20d8eec88eb11ac23c8dfd1bce106c2798e0081b70154079807f101648e4372800900da01ac06d841907aa) (ReplayFast.packedGroup 6 0x3674203800d085a4afc8dc8d8881c7036c03e802d01b236640e6808906aa05d41a584570216038c13a827b023e36740918d91076625140158047009232f46bf8d85019213441179222824700b406c811f1b3a01f46cc81cd07ea18a40ab411f81b60d541a580e304ea00b406c807d1b32081c7a940e381b600b406c81cd0112038c08f870f0c7e054c091891082a7081c6bd8da504ca34a208fc0e3005a036406d8d7b00fa36640e68d9d023e369413286f30c4a054c6c883b3128a011c6bf8401261d054e1e283f508f210a465b411f81c6243404440e3821600b406c80db1af601f46cc80891b12097c02c80e31b2207f442d88a5023e36741fa890f25ce36946d6870b1f8d047e01680d9011201f46cc810b01b635ec6c4805901c6364438783e9121e369431c932881c736241888da5023e038c6ce411f8c0a100444e410b81b200b40e68089001a244206dc02d01b2073404480db001a244401680d901b601bc6c8807d1b3201ac6c0806d1b1218d42b085670a3a01346ca83ef2136432c46a8da5114e36b442e864123d60bac8ec87891b51036e01680d907c6073206cc299011205e40bd810b0012244406c81c300520ecc104811e81b3042c004817724e2042c00482990112036c06c83e524e605ec0ba80c3045e10f4488835502f20d2c13a815302de234449a8937005105be06c83e50532042c0b7800882a70554208410b810e036603e80d9001203cc085806913ba2952085c0d9001201a42b0856700fa019428e808915da083c004806900c60d2c033835504ea03cc4d08475153a2a8c55083c702a5036614c807d011205d42b0856702f6244406180db045e042c9a8804d00d2019c03180650a3a000c0b789dd0c7203620b7c17b02ea030c1179273087a0552085c2990216022a08fd273011205ec0ba80c30d3208bc21e80db023e01f44ee825d1cca05563098e3c82170a64939808902f605d40618699045e047c488804d00d2019c03185d901b101f6085807d00d2105c14a410b80fa0ecc016808902ea073408583e5081e10546ca8d9d0e0a18140aa89450056011c0248d7f1b0a0d446d4861b02de23ac13886511b4a189c334925b0e4236b20b7d19123ba48ac18b827e82ab10546ce840f1b2a1c141f28d890c564afc9518d7b11d201bc37281550c8624c48d382590a2207b402e8d8082ab01bc450410b821600b4044807d02aa367494d88f482ab073430a863d02de047c330410b805a073403e808902aa3674085816f1af64a6c6ca83b306aa0d2c4a28d8904ea097c5768da508de32da0aac02d039a4a6c6ca807d0c9e1c140aa8605001a096c47582710ca23694313928d0a1e36b20aac02d039a0ecc04489450bb901f694d84a3005a055422181cd11de18146c8862900fa365482e88eb11d248e426f825ba3ba464430281750056011c02483c11afe361412d81ce89bf00b40e6808909be01341e9846d1af601b42eec0db042d137e26f846d07c635ea251c15509460a5226fc17902f6284c50a802889a70ff41f58eb489474a6c221815506aa0d2c0bb806700c609d42518eb51bf203fc1fe8cdc8947110c94d834b00ce0d5403182750ac215ac0328299011215642b38629094637f46f88de707e21c1484d88d523c6384c33480af023e137c6d844a382aa110c94d834b00ce0d540318275053202240ba817b02ee0fac66e80f301fe030c06280db045e10f4251800488874a6c03e8ebd005a36740aa835506963b4c14a806700c6134c619827511a50a563c2800882ab01f40bc817b07ca0554221841d05320a5475e8ed309a6177474081c30052461470280ff129917762698deb2791134e03380631d0237ac7024299801a0104004429589a602240ba817b05320a52269c29507ca02241aa81750ac20d2c2b3817b01860314117843d0d320974026806700c6019406c8275015e149400184a38c0e38f212ec17502f6031421e80c3045e05e49a8825d0052181471e80050e0a25548c2841084bb461412e446980c21f2a12ec1c306964e7c2ec825d1342276a12ecc3115f2097475a8edb08cf0184487444380fa00b46c88d9d084e18a401681cd07ca055a1a8d3770582227a0abc6050112115c0ba8911019201241178d8504fe477447584d282ab0f9403e802d011205540ab8d911b3a362403083510e1649dc6d2435182ae01f4213415782ae0a56043800882af055c044415581120554033800902af010408f41558dd60f9403e802d011205d40e68d911b3a18a42138457023e032402492a3045e3614475814ba3ba09fa03ec07d0cbe00b403e84211b22106c1f280890c2a052c6c481550cd218e40ab820d1b0a00fc14a8847112209fc98e9342852b18d403086e524ce07b20abc639011219a40168421083636540e683e502ea05ec14a844302ad0a560e6861504260704125804903c61ac414a938e829700b403e8421083636546c881cd07ca022430a8203040e052c0ab83511b4a1bdc2358bc886a31c84334925b052b36341a1834b07621c1c1d58a0682af36346c2803f0c260d642b58179068615841a8856705c236a435e884f11320f049bb84c9012235fa0a5c207084200b46d6877f1b1901f6044861500fa052c03e80890c2a48b403e8355069609dc0ab800d009a0a5403189a108ce11a423ac0f306aa0d0c542820f0499))) (q (ReplayFast.packedGroup 6 0x19c62c691e6813302643384d699c0a35a270bd1731c1d384e3ed8be49c1f165c0ba90931b5a19a40664e0b8b2642d434a8dac9c13243404540bd8b2a0ddc05e4d699ad21f6c68f4e05973a1f545f24df98e4245ec3a54df5898a15b26f8d14911a137b616f861f05c537ae49287c09bcf085410e8067236d37966e28be29bc70ec41ca81b29bbf0e145c54ddd8b72069a6ecc36d196d280e5018dcd96ca0a0c5a64dc58f9e2f926e0c5b902c2069a6dec385071a33fa60fc7d7183d13f63ad84bd0a52054427e4d758c921dba65ec83b1ae932de1cb83b098631b4465b4a03997a36f42cb81751a521e941ba8dc50d2e280c0dc83a322e636b2501ca031b821f6c6184d218b76459a501cd291b82347465e8a031b7a165c0ba83750372371434b8d209b8b32f48498dbc9b8332f46318dbd9a5206ea6dbc75b1b6712f41c0c5a9070136c6031806704e934866908dad8f4a4ba406685bb0c8230ca690c7d71a4134a61ba83310762074c1988375068e0d241ca8d289b531a8c661c8490761077e1ba81df198536962f785f50dbd368600a8027027d36365f28d898fae2f826c2c3750e8a1aa43da4d818d461c4a0c0c0a9030135fe1b582fc9a670dac8ac4cbd9a6632f41d68cbd072a0d241a3837503a634a26bcc5b7234533ee3ab8cfa9aef0fac7ba4d7186620ec265eccbd1ae22e72486c065121935c61988d709aeb246c3d840f981f209326b8ccbd173a0dd41d84d6f8eb640426b6c833062d027e1ad8569013d35ae5f18d678fc62f826b2cf350f5e3cca699ccbd173934be03281689a5701041264d2985be4b848b44d0180ce407266ec04305c927461d089d090bb1a7c42e4cc38176093265ec7e717c5322e0608c8a91f3164447c4c2b8fce30aa482c5bb0746241265dc76b0f991a3638b865f09651a2e1bc8c188baf1a342eb868a996f1a444264cb58eaa1aec3e04c8b83a609424e8c6dd0db6274263ec6a504a1318e351909298c34c5c17e4c33a2ce051a534c3a10dba09dc32488fa920b241453488fa98631fc46b34c2b8fe2359260cc6a12169301e352824e980b154c2b1846295af0d1c16f4abb8f56089c1ad49518b5e25424e6c0c113992ade10f824e954b0e2c0cd49db82f20a9c8ad413581ce276a05ec13501792a8e069838b11712a8603680ec953f49e4006927c951706340609282950b1d2c1714a7d81da097253dc67508b5234e2bf868311a529d6334824e920b3984482806d04b929ce2f0936694d34e344828071034d284e1a7834106aa26824f2cbd902a22cca4eec34f06820b824edc0e50051275e64580d51859274e154872c93a30dd48ad9173055217f24e6c59503212706419889493771b6438c48ef8ed223ba0dbc0cd036d268e21b8439045910fe2ac856b087e11824d0d173213a0d6a4c5c2a906b5261e1d9842292a3034c0cd494d82a206524a2cc1905fa35224a1c5e50bc21dca49ec8f7109523fe1ba88fe926f01c448241e183c20942499c01f02d124c637381ce92231c9c2fe490f88ae12da486c06304b9240e04c822c920303542d6819a91ff093c165c2cb06b523ee2dd83a30f9923e609c819091eb1b742fe48ef8ec617f2469c0ab11a3123484848cf844e213245cc5a9033522de1bd80c104a5229e36d884c9143054444fc5a9033122762b1845a912b160c9c2489390421c4a433c223229d21960e9821c90bb0dd40f088538446093a410c6d30dae17f21a8c39306a105be1f5816e903f03fc433481d8c5635e2407c367274911061fb844086730d8419c46118c52417206dc61101b51ffe14393988f03121461844d389a61e023fec48927291fe601788f88f9701ac99547a3807e488a3d0c03d25811d4e02c92f48e3f1e8438f474f86ce137a18bc36b062d1bde01f934283fb01840fe46e188064c4a367c03d26ed1b2e1b490a48c7f0ecc3a9463780be4ae212dc61d04b5048e16781228c4b0dcc89d46038b2e4dea2eec397242a224c3e445d987421b740fb918089bf16049d44137826e0642254c1f32515128e2d9839d0f9111d62c384af0ba5110e2be938485fb160417e4415882217f43d482a922b510460fb86d723010f8e36c80cc8703484c0cc4351a2da0ec218cc39906310d2e21885790a9d0c5e2c1818486231ab485a42ff8b7a06e217ec0a903090a661d086d90f8d0a562d687c90f8a0e0435d88e1033509761d192ec84b7012412581e282df00cc302862901022034405919124720f0429493d682af0bfc19b82fc82a71e843d187f88247044c333411f80a64ab2085c06523d1038e32186de81b70b040e740d990a607b203ec7610bf900b60448355069600b403e80d91b32036c6bd80e31b2a042c08f8d910c7a0fec0918d8904ea097c0ab8153196d055e237933f1b49054e01680d9023e364408580890696036c1aa812304ea038c6ca84a91b4a197c37b8bc8824701f401680d91b32038c6ca810b039a047c6c883fb0766251410180471b0a35fc80282071b19047e08580d9005a038c6ca80db1af601f46cc81cd08da0fbc6f58d89040636146cc8d9507de0f142b085670c2600fc21282071b1a40146bf874f1b021474697410b81b200b40718d9501b635ec03e8d991b3a1c14203810b23763642085c07d005a03646cc80e31b2a367420380db1af60ecc0858945257e3622085cd991b2a) (q (ReplayFast.packedGroup 6 0xa0c6524dbd986a0a0c6164cff870e0e3c67f4dad84420d8440b4d898d4a22da6b3c6c71b99356e1b287b09aab32d44a88b64982317b49654a378c3605d41c9822322e628dc1ad8725024617f40c881f704b6460413a86391821352e00790c49a931c9447a4cf983fe093205fc1d5017d3186630890099d7008400d8e26946f28dc4918ce786fa0d6a665c1d704a1308e21b80ae94d31634231494586c633e40c14925a62e2a8a188c09b08750a7e1d187a702ee45cc61191928463007c00c80ec80fb06ec0d9823100fa0a7c1cb836f0f4e088c0bb835b22e6280c6718923044629a406692e90db61ca42fe82b122fa075c00f8011018a093203ec1b300fa0a7c1188b1914062ddc1b7839707620c7c742890519ce163c1888a0306c62514737883510e224946758ca519960a8473c492586c60dbc1cb83b1063e3a14673858f25d20c443518d490f6a08943978721124a1d440e4865b04a2247c10b4ceb85162f82673c36f072e1e9c0bb9173224a308e34b8dac80fb0a7c1188ceb00fa2c62441c7391ab501f60d98be314062ddc5b2836f1cce160c1b5807d1106339c41a883b10e2246c39b89250f62072433a82509107399c1b5879d02e2352c10f8d670e6e220a408c3851021249649282c480fb0a2c1b783970f4e05dc8b989050b76280c5f092150daa4ba43688c231a92089412180c5123e0054008800d042e29f432d807d02d135262dd92150da24ba436a836f072e1e9c0bb917306b63524491869f1aa9308e1b7828b0142308c5f092e90b76485436886d510620dac3ce83970f4e05dc0b88a030d4a352410f8ddf124a22026aac5bb25d21ca42ee48838d4a09440e48b8b070a0a844414d4b84a61a946b34d49a2e60d6c12789230e52075c2fe4c2183ae1aac12840bf817e0932395c72b098a0ac214fc29f17c9307e1568314982309347118216898f131c396429f853e06ea5fbc7a9055e0d6a491c5f9004e0ac2161c01f0022031214fc1b304620dbc49183930446280c0bb829f0f9e30843d2835b0586307a14fc92304620dbc0bb83930446280c6f287a506b60b0c5fb8a030462248c6f2836f02ee0e4c11187a506b60b0c7328363053e0bf4608429f940608c44918de51cca0a7a161c36f0d46355214fc83510e20dbc1c98ce31cce05dc11187a506b60a7c6aa86750d2e1aa416186a3039209346a48d4a85870d8c16282c30e5e3a747374d49906a21c441b88ab1cce0d8c14f80a11b121edc2b7858f11a239bc73c8d489b131c943338e2b002249d26aac8530f6a464c0eb87251b79352e3eb8d5499cf0d8c74c4c23862e2f8a608c7d71a9525161b18183128930261be83109247248c0dd4bfb8382070c10a49239246394a5fbc7d719cd248e118836f1bca33ac65a8d8917ee308c5fd8c1101ae1b1c2d587c1124620146e6831118113736218848d090136261188ceb1bca3a445f28e6706de362435191250f6a163c3978dcc9d2308c4732c36f062137361b18b8b17762f4415082fd19f3049c7224cf783aa02fc1284ceb8462338e1b78e8499c31a843d9423184622d32441d10711053356010801301851a3625684df8cbe1c6a118c1bb04622c62164c7210edd08c60d980a706ce39941b98dcd14063a541f18c19046233846758e8509be160466a8831106e1d641c4891d1156338c2d588d10f8219d435d868d0e2508c61b983e31d220f8c118879f17c908c61b98e8506ce029c60c8e99106a21c441b88ab106246b418f8ea1014e0d9c0b882c919ee0a841184cf799ee33e42c088d0859319d411c87b50e5e0b22750c12717762f445e385810b1e234433a91249d3b163c3db4e9985fa2eea74ac29117c13a465f283891d1b3a145c54e8986e61eda65dc39d19753a161c88e81865e0ec273ec1271cf31ce41634e758c7a17f2738c00d01d937061cd8dc09cdf049c5e84e6d86e60ec26dec58f0ea132d66de8ca507123342492c2a117150c661c785af072607cc1978319108a24941d8833f06820c5465a827686330cbc1c785af1a3a0664067814906320d3c2544e659cca06ca72dc0471cb5026613780989ccb39945f14231858608c44404e6ba6e23ee2733c323171539966e68dc507c6359a731c61709d1396630c82509caf16ac3e0418386c615f4093818291430e1c4504e558bc21d3217dc1510b520bec7a481989ca7280c5bb4e4d8c2e1d32724c3170142117a722d189058d32f62c1836b197a0c5a710c0210026031267dc3b709c530ae6158cfb19fd30ae3ac875b1ac123d636d88f4940739140ba8c2b06f21e945018e2103720e7c8b98e491c1e384a724ce21173939160dd8e2186623882720d27100de018c2134e3d801a04fa71cd03b1fda03d47c14e2b84ea09ec6d2925a9b73008c00a80c29a3f16bc1c781989a3b0e3c6dc413b827646aa299cbd10a662eb205bc229016e493a615ce2b0372280c71c8c2b1a3a347a71ccd691c570cc47154e3583ca1aec06782789c5f17cc2f5877298570f8c6154e2b9c5638849074e2da3461f1c2db86490ee538ae7108e2b03720f8c5014e2b9c4235a2714c1c5038609da20cc27b083209da713c0eb273d388e03192709c0b07dc13c4d1d8fc638141f18d1c82bb1eac98a415982ba05640144e2194060db48d64e1d870e24024c5c7a913153866023804905c92fee5fd87591845) (ReplayFast.packedGroup 6 0x283c2208383058a0a8c0df46d387f23bea232c4af01921c3425884650da6190c82c929d002e42f42028dd51ba224fc2018ff4927f172c13546d39fce17442068fe488cb087403c84af01921c3438584b1090a1bac232893f12822a345698ad114da10c4656868315ba16248c986250f660cf41a08379158a2abc1408a9d042e1b4c36b82752492486c8b08fb9024e2b52656c581089a22b441d874e88cb03ec2328fe922c23eda232c0fb00f211948b08fb50ba21e4c733446581f63f447f38faf00a6180406c825905060a1c07781ad18e5087625780c90e1a1c2c25892c3043a11944dbc5d10f263f92232c4b1095e1c2c38680c90dd608741fc862900aa01e424286bb08ca03ec4db86010ca223a491c92af27ae22c41468283195a17440b78e66995b12c413980ef035a32b24dbc16f1d4122c62d2865111d226dc63c8bf102a610c42c08dcd02e222c44198885030212f4969446587f21bac9b68a8d15a62b44218846503fe3c0c7e6446587f22b442328ac51dfe3c0e01993c69dff0eac7ef446587f2189456e868308ca1e34750421da5863fe47f38efb043a07fc7ee83ab1dfe2a345688ac50d06189456e4eff81f63ed413980ef035a2e4a10ec079043a3f2c11c8a8d01f63ed49c68273065e317c1438c729df70fdc77bc5d11fe93bce25780c90e1a174479187931e413bbe7778afd0d062b92777c67d0cf62b9a776c6390c8a085a775c6eb087a1f3c3424deb8b1a4c0c27440d98c5603621c6c5af071a42a436388451bd53b8e352871693a31e9c4e84edf872e1f2276bc0330c160f020e8c61303a1099e0198629256e4a8a070c08f04ce0382768c63524c13b3687884031ed13b2689484cf22710b861b682e107613b162c684e283a307441e14e3d803238f2661c36f19853b061a483b09d7b00fc35e8eb5a31a0f0a758cf910f5e3e52756c8b30b853aa62c392d10ba53a961b987b49d433fdc2e88ff09d3b0dcc60c4e9987421f1a74ac63d2539213634a884c929b037447044fd8b5213f20c0c581030105be02a816e903f016c40f48a7870e2532263c22b114d036e01d80da855f0abc26340df86aa00b433a834304a5015e02b80de97ef05e45fb40738a2201ca748c3fd1f1d2a960698aa49d0303ec07b80ff1e3d0f8608381051e3901ce03983e09cf3005c00680c29ce3192c2fe4e679cce3cc40808fb2993b327473881071e6139c664e903a9cdf38d4705ce0b1f1d399e07b80fb1e4139961bc87ba85c30d1c19e82e09ca7007c00880c6822b045409f4e278382389a47cc5970f750dde1bb88f890330aa440c493d927a1a1a71ac40507da4452713c1c5049d382e1f58f769a1715cc2b88d0a9bdb19d40164de586f24e3c3dd4d6b8bca4fea5f6c1c11ad526c60548bec926b26c449a8281125d26c61468287136135be2f093ac981b15d42bb8573181920663a084c089bb137440c4d6b8386084a666d109224e0fe47c149bf937e0222652c83d03312f3e05580a717dd0b462968531179d0b2e16882ca91771e9c15288ba8237067c08d42e7869e0d041734c9d81f603fc7c14c8f8a622e62638c52d169531b61718721150b37b45424c33864a2942616c287051a2cea499c01712651196341836908c92f862fc85ef0ee528de2fc85e70ea127960bb8e0b034d275e30190872125248e2c7921b0f6d0c3e39c894486030d6c180827485f305d4619407d9bca38d4187807d02ea0be43d38371072e0ec418f83311ad61eb42cb86032126186c61687c90f8e248c2db866902ce27945f08291051631b451b89d718e235bc6474c6d994a33343ad8c6c985b01f46b586032126186c2cb82f9072e0dc41d88331063e1e9c0ba91731c6a0c3c3aa872117c2389c148828b0f8616dc93f8c6d185a09e2636cc9d186a32946688ccc985b1d541cb87a723f233941ad826f044648546388c6d185a16dc15082fb191d38d617c839d00fa37946a4c3711d01248e3d380ef074233ac3e3826f12460d6a4f2c9e51715248e4918d489867165c6194e2b8c2a460a713c7a722ce1772674c61f0e992396390874d0bc24762441c8e5110633a2472c73711c9388e711878b0f2e412a711d02d0f1240c270bc32f06620ac2707c61d03c5382e08b835a9bcb0c3c0dc4ddfa0a21be48294dbd8de21bb482742ab803e0aac9c84dad8b2213926c6c3a302ea1e9c1bf8e16861f01f40d48d8d00fa06a417c87a7074605d48b98e0f241d045e18781169b1b0dfc9074d67801e39c26aac00f001a03aa488d167122215b23bac7750f9133fe0bb87a722e6382a08bc11719cb1ca41584cd185420bee1c382fa8b5716ac06b8d66830f0d8c2be8186939b0dec4e641378b220dec05d813692a30e344a84cb5a3863732472c73519c90d7e1af82c685f30be45f241bf837e23940f542f985f21f7c5f04c9385921c8472a4921898615b243bc647247d205e3b285248e4b011491942f99b1a2e745018b7700fa0dc474281a91bca306430190930c3619d43518c93235a0c7c3d28175072645cc347872f0b2e2ccc0b98cff17160a845f28977169a1e7c3ac836105f2217c4378817058e087c08e835b03221c942fe88210caa07dc83d42f98b5e248441f88770f82347471a82f89927280c5bb8dbd1bbe324c150879f02e632d46aa8b65169a36b441f4c9399260a0c6684ddf98e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe407188eb232248e40228e9325ce39fc4998725083a39ec01e90812016239c6df8e87087a092c063410f8402082c73980e311d646440f3810e82230d4c1a682010416079c18a83b3008a1eac3d485570aca07042fe861f03b63a3c3678e1b02160444288901683cf0ecc3d5856906b2157c2ab81c106360f6c43b8e7f0826187430f8e7b1d0e05bc74740018402082c01c80e311d6464437287ab0ad21ea41ac855f0aae1e9c0e0800103ce0e0c1d986470636146443b87770c3e0bac1dd8e7f258e3a3a1ddc50d03d609644838e03258e38421c1c1e700020804105803901c623ac8c886e50f561e9c1c1806107760f041ef826106523b1a1efc1eb05d624221e0c3570f520d343d3825904ee07ac32082eb0eee144c30283c11d76132444692c71c3e470476543838402082c0f3800101c623ac8c88357069a0e0c13b88e70c8239dc02d8df300ca1eac3d487a70382067c93880eb0dbe36fc01188210896187474343839cee016c8ed8df283cf080410580390dca079c1c183bb1cee016c6f943bb8a1a01846fd438386a60d341c141e783ce0e9e1a9834d0402082c1c1c31510a1079e1c18201041600e4372804506ae0d3413a81e7074e143470a82ef1bed0e9e6f983a71cf6104c91943a781fe29320f3c1e707bd0e0e1a9834d0402082c18a800100721b943d583570f4e0e0c13a83bb07be143413083a71c190f7e3d587a71be609941d38e8a877707ac6508df3082639ec07f8a9887070ecc1a9834d0402082c18a803901c623ac8c886e50f560d5c3d481c1070607ac48482770c8645842fe84130c3a39ec8058e86874f190c374438384b20d4c1a6820104160c54484403991d222441058201041e01141a6835301c63a8c74180391d7e01841c18755269a23541779269062a3ba4721926510b6229476884ed02ce067c703846d1daa10749194383841e080410588e901c63a0c44880391d7e18d403081c11e0a0e0c0f6885b114a3b4427683df0c820e9c1dd43df9d0618d403081ed10b622947688ea306ae0d341a982771dfa119c84d8e071daa03bc0cf83131c8613cc1768ee9083a32821ddc7ab0f520d343d383530eee17f41898ea306ae0d141a683b10756273c1d4d1fd04e90e9e1078201041623a40718e83112200e475f863500c20e0c0f6885b114a3b442768f050f521e9c2f0876c8707083c78282011d061eac3d3825904c23bf4194c6410dd105be30484cf088a0eea01cc20f04023a0c3d583570ad20d642af834d0aae15940e083b302de3c1443b831b0bfe187430f81d71dd2138c77c8f01099e4b1c1dd8039087a11146ea8ed52562104c13a8e0704be32e20b7c20f0402082c1d98ea30f561ea41a6835303821d5418a816f0bfa187c3bd8f00856b0964374416f9d060bbc1ab834d0c8609dc77e826116ad038e0b787ab0f4e0ad4739862b04e24a8c75586eb01c50ad61d987ab0ad21ea41ac855f0aae070415a88770bfa190c13887831e350ad630e861f037e18ac10ec78f1d1d06fe1ef81bd8f1e3c320b7c2b502a718a43158e76821f1e0c74940d984c211a2068d2390dca1434745920b1ced023675f83ed1b3d019e31a875300571b9c13f400b896212bc385870d019205bc06c8ff91ba6373c79190b71fce019c7da805b011a3f2c0de823902a62a3463c8bf118f610c42c0847701aa035c0688c2718be17240d6839f18e6069c1d482fd246609fc418802b0086211c443800b021e3ef20a9c0c902a50236258808d02a70fa477b408d84023f540228fb50c6a1d4c42d88a50ba248cc7688ff509e63f02033c70d01b212bc06484b102de3c8c85b8fe70e163fe403180670ba23fd40468239258a3f2a046c3e901923f5403181531f9600fc13f87a3108e1324268808d210a3ef47e0800f2441054e03192c481b305bc77984af01921c2c25886eb216e054c06c81bf043a3fa47eb86290c0a194419488e8843b180406481bf00c6174410e862b0ca223ac474919106523f943d08e6a8653018c842800f01150a8e11c923481b3054c25890b7095e032438581bf01b1052e00b843a81b312bc06486eb0546181c194862b01b219447db88eb0472052a194c6071fae3f4411c862922aa09fa151c6eb05463f5c9648fb685471bac30082a31fa23ebc06cc05901b10a8e30084b10dd618a41518fab008a194447492390ba248cc7d988cd1f510a8e30086eb00b6036410ec5d10f263f4a06cc25f01b1054e25890b7095e032438586eb00ce08040df89b702a617443c98fc882a718a40648485037a181c32888eb11d246448ee923902a609fc11c8dd71f6e016c95783d508e611dc01f83c111121bda0dfc40107d617447f2406780ce09cc416416f843a12bc064870d0e1612c424286bb0dd6119436981bf0ba20324151816f00664f1c7fb42a38f2603ec31480551d423f4c300881d01b223a4141923918f622c4768423b907635fa0dfc4b1095e1c2c38680c908ca1b4c02a821d00f23f542e885cf1fea06fc11d82a305064a840fe42a39ff231cc10d82170c4a0cc463f83290f5e3ff211dc6bb050e0ea414683a708d207f463c8bf118be216c17e86d9114a20c464091d1123a395a0dfc0c91faa18d47fc8079151a2b445368239047619dc34186810e9e086c56e8831106a0c7c8c986250f6621d44388379158a1cbc0198aaf0502) (ReplayFast.packedGroup 6 0xf7431f8e43063a3c1417b810e81b31eac1ab834d0f4e190c8b082750dd101ae37788288073079c0b780d900721eac3d487a7038201ac07083b30bfa187c78081110a321db2088c77b1e0903860f3816f00d63a0c0008ebf011a098c10e406b822205bc0f38e8300a600e43d386230bde087432386411d7e3bf411a877105d607bc42b92ab00d637540708e07033e47e43e540e180a603d423c80e080d73bf475f800100d6381c046846680d701240e0806b012600a40ac91f8846b13b42898ee9006608d210ec16f03ce03643bf8f0483cf0364000834d06a60bbc32a863b0cae0c540f38345069a1e9c1d8821d19ea1f5c678421d8f4a0c9468187e31a09079e0e08619043a1dfc0f342ef838218643d587a905de17f2178c7d1143d0bbe3d282ed8f4e26143e78980822305bc06c8039000207046cf8619043a364c1768d8b0c6a01841ab834d0f4e0d4c32a863b0c720c546d782771b4e49a4177826110b6329c0888cab114a13b435f83d685db08746c98d8b0f521e9c3bf8daf04c60344289876c84c718d403087a90f4e1db4131876e856b0ec44ff421d8f561ea41d98e7484030ecc43b41ed90fe4cb20f5c7990f1e3bc206cc001043600046c781eb1d2e0fb47398357069a1e9c0e0861903da195432b863904ee3aac13080d919821afc65f41ed9ce61eac1ab87a9069a1e9c2fe81ed04ee3aac13080d913d2275435f865f13c107b63d287a703da197c50e87cf143d07b63d38da483d71eac3d481c1076605bc75186191ce905be000864f0435054e02988ed256604ae202934682170fac6cf40e38f5e175a01cc353069a0c4c00083570abe1e943d38565043600e407186550cae18e431e82770a4a042c7598e931ca23c6c1768261021f32a43e78caa82170d5c1a6827706a60c4c087812b0216054c6778e3082a71e9c17788d519ea33c408886c11c9504ae1ab834d04ee1e9c73b8ec705de0984088cca30eae32aa087c357069a09dc1a983131ce638cc74b8eab05ee13e4087410b82161dfc1f68d8e82170d141a683b106a60c4c0958e9681c707041a9834d0626000410d861900721eac3d485fd0436042c2af8565076614941a9834d06260444071815302de079e6d783ed1d9d05be3d3816f05de0bdc71941539b160fb473b411187660d4c1a68313068a0f9420d865f02220ec40a98e311d260eac17889f482a7157c2b283b30a4a1e9c0a982ef02df27f43ab89f882a7394477282ed0e0e27ea088ce731c663a5c46a8eb282170ecc1a9834d062604446c78e731c663a7c0858e968223157c2b283b30a4a04447188e771cfe3a4c27882f113f104461d980d10abe159429281111ca238fc9a68e3682230ecc3d382ed13fa27e43ab8daf1d9e3bd4085c033141d038e2af8565076614941a9834d06261e9c4fb8a17143e1d7c7598e9305da3942068c0d11b360fb475d40d187d2100c6c940398f521e9c31d876e80030804105800107ca00e406880e30e660444085412b86ae0d3413b8e771c6e3b1c17682610756327a088c31b07d6054c1a9834d06261ea43d287a71d2e39dc71b811109da4a6470f878f0ede3b2c2f084e10e9504463d3877081c700e4000820b01c604441f587831d2d04461f58ece821f0984651410b87d6100475d4039800200e4107820b1d460eac10782011d06082c7518e4305da0d341ab804500020f941a9831303e209d4703825f068a0ec464f40e3800201a41f292c481a3000401cc3e50e49000610780010072038c75f40398002083c01c86e504163a8c1008e8301a2390c91c87a700c218d40fe91eb1da223143a9825905d6043c27692cd1df9038e000820f00721b941058ea304023a0c0688e430f521e9c0718e0704be01643a981e924d2188c17583831e09038e10782010416000401c86e51d463a0c0688e4324120e9a068c7ab0f4e017496b82ed118a188c0f482b51df9000601c92390dca082c10087ab069a1e9c1a980e311d64644000831301a218ac286811102161ea42af87a70aca38cc6f48e3f00c604ac728816f1c6e14740308777118a1904725416f8f5615a41ac855f0aae07041d9864710ee187430f8e471c9e05bc71d841305d104ae71f855f0aca1d54177934d0a3e07ac71b82610256392a088c50d0c5604447198de903ce394417791eb03d638dc130841722c2392a0f3c7a7063638dc03081fd1da2231412c84ed259a392a088c62b0f561e9c085c05d25ae4af40f688c51d563acc12c832881a308041a9834d041600041898039247201143d487a71c62042c0a98e77119a017c31b8e7f07aa0f4c74984ed0eee19040688e8b1be611ac0318e7b083a022a085c001040238c41058e7306a60d3418980450abe159408586471d26044473f851f1711044603484170115042e1d987ab0f5207042fe861f04390006100820b01c623ac8c880010c4618ac0888152800300e437287a90f4e0004085850d03da07bc12c82eb021e079c32383838a321dda0f3d2390dca23140f782eb03da096428685690f52157c2ab87a70aca079c3bb86411212478a0f3c4ed07aa24246fd410f85d6082c08789091bed043e01c86e524d2242470a410b80020804105803924720d341a9810f1cee0f5427681e707060c5408543838f560d5c1a687a70c820ea437441e781a247f46f9410b8402042c70d8e770416)) (q (ReplayFast.packedGroup 6 0x98e1d993bd1b31092e2c39396846b173c2e4856c83f7100c1d981fa843b10146bb41fb87f60fa47ba41eb803a005404541e7899a221a0eec0d51a39072e1d984b10cbe108a0dfc58d19f506f62468a28831717340b7c7a70b66459a0b6c5e70bf21d340b280790766100c766878b2235059650e87e514310566256898682a716cc23a412b89aa0f0a094c40b0c0a00cc1df925300fd04861828e5c823f19a4336827a81fb17842f586b280ff013c07e840b00fd04463038650821f1b94851410b8c0e1842070c7c30dbd03662c48e88810b11b42358e0c80d7014c035408188de37ea02fc7a90f4e1924185876e80b7256433c8946807310141f58d92800f490c6cb83f91d6d000601c800707ca4b0c003805b0072080c0008d93080a3afa003c05b007207fc10180811d2e3afc04280070072080c02d80811d7e07fc02f80d903f63b1a06cc7ab0f52496c74b8345069a0ec41d5893a800f020402d803904063afc0ff8e970002036400388650f521e943c78ce91d95001e040805b00be00e40808dc7009203ec6fd82031d7e181401981e325224a14159817d031210f470f83bf112e226c41588150252001c09540d98102016c01c82031d7e07fc74b80858c3e042a040c08100be00e40ff820306a615940e083b300ea038430f81d703ba021406c810f020203ec6ea81111c0d043e1d9810101f6047c3c7810f1d35047e1a985651bc23844088d2910126062484b40d981b2040407d8dd525b6381a06cc10101f603643c78dc325b637da06ccde125b63842042c1c1007203840ee81d70c3e192c040805f03fe080c06c8111010a00e410181ff00be02040e080e10c3a187c32580d90222075c2ff80330f4a3c0477c8e4300a201fc4069191077e1b8421e8ee9081e0482042c075010a043e7578e3300a2043c138878d1d564ebc74f40858f1e021495988ed04e21e6478b93af1de1036606c81119daa3a6c3c78ee081b3420c06c80331e023ba42e092c681b307ac757878d1d3d02060e080390102187c070805b01b23b0c1018ebf00be041c3d587a5022210f422386b70496371a088c605006617041df40d98072080c02d81c10102187c0708ebf0e0a121400087ab0ad21ea42ab867508b6109c2228a111a5a496c38a408180be00e410180010382020406c811f01c217fc0a981590df6194447591910221056672181070066111402893b682a701d4325934f090a192c03a92a882432ec45d286831685047e06c86750102017c02d803903fe080c74b811f1d7d0446019900a81b30364040805f007207fc088861d1d4e047e08f81be8223036402d803903fe07040708e9702171e3c76540e18f561ea41d98e7081b3016c01c82030f561ea40e08ebf1df20ecc32580e08103017c02d803904061eac3d481c10c46020406c8ebf1df20ecc070c61d0bf9036601c820303fe016c02f86230002070404084850f561ea41a2834d01b218742fe83b31d2e109c15a40d9837a3a9a040c5d5006611141df889b102a1b1202fc05b007207fc10180010f561ea40e08d9f1b1e364c1d9864b01c217f202dc0d90072080c00080811b3e18a430287fb03821ea43d5810b000200e404082031b3e036402f8d8300b604842fe8027004601c49ad81691afa07cc90581111b4d04860fb81f90c8a369c905816d1af9016e31487ab0f5213b41ea805b1afa04842fe81f910a10486011935a80bf042c06c8039040600040408d9f0c5207fc6c787ab0f520d141a687a70382017c31b92af07aa36bc27686490eee17f41d881f30756044450689cf0d8e369a085c039040600040408d9f03fe363c070c61f0f1e36aa06cc039040600040858081878a00e4101800101c2023401c820301c21eac3d487a70102188c318862d1e0a3bf43b781f30dd1020601c820303fe038475180550102187c780877b00660362040c039040607fc0708ea300aa00cc0408f010ef6036678280d909da072a040c0330072080c3d587a90f4a33a43a581d30992020440691911dae0ef477c843d0d6d047e47692b30d89043e01988eb11da464495988e700fe10f408080fb1b864a146fb40e187f20154381826681b31ea43d386490ed900e601c80d901c2043c3c38e8e82231eac3d386e881c3000407080d902221e1c6d54111821e00e2070c0e110b64acc06c80530255038606c840500721ea43d280e1007203640a9860500a62314315811f04b2194437581210066047c145828902ca20348c88111265904863d380f11e2d04463d287a70e721cd43eb8d27066233b2087c7a90f4a038616c8ce881b3038406c8039041a00046cf8e8300a61eac1ab834d0f4e00cc08782751c0e1ba407d86230241043e01c820d0002367c07080d91d06014c087811110b64acc0c593251ba9044602981111e0a18cc0f782eb10a104463d587a90f4e19048ba86e905d60442087c039041a390c07080d91d0600046cf87a90aae1e9c2b2810f02b20b6419682d71e0245d471284e91e0a135417b8b8682b300cc74180530f560d343d3835306660204175831d1016190437286e9022309640f4410f841a1ea43d287a7065e0cc48ba8ce91e0a1de478040e181b200e410680011b3e3a0c0298efd2542231206cc039041a00046cf8e8306ae0d341f2808d07fe100c76a8ee901b209dc77e82611d060d343d287a706a6) (q (ReplayFast.packedGroup 6 0xef6854843101ba122447043bb92ee1fbc4be42f195ae0ec2058c60321261a8c1bf859705e2064492485ef016246b41d883910776197c6f343bb877613ac01543bb928226e414189d48163180c84986a306fe165c17881911d3a08d40ba87a5075a3a142f385f926be00ac2fa83b30046048c1ad822d12de197c2118429265e02c4102827887571e9c69043a98d42424a1d3c57d0e72457a1c1c37d0d461ed21acc37d11c50d4e0c18f0f09ad03461da86a501a10d362c7834b8d464492194c6d904f50c4e351885285f7009c00a813c85e300540118e9d18c6031a177c3b71b590b5e1bf819085470cac7e242978b1e13a2138c2a106461d6c17d42358f4a05d42cb916683f70a9419583910625072e6e69199106104fe4aa8495145103462ca80c108c5000e17781cb000501e65088a1b0bea179c50e86af0cf202240b782f080b716243d283b5076e0342001c00300f212ac02d831b0f4a08d203cc2970bde179c330400380b600ac1d9800304961ab44be8079084a250414889b880f3016c4be82dd00f21f5c4ae407980b616241da800308ba008c00a824b0d5a030c0d7829704120edc3d281750ada16c42fc82dd0bde1db410885f50dbe25f413882dd00560ecc24b813f069607ea001c5f50bde016c16e86df0b1200ac2e985b50162000c50d8a15143e28444a089a70d7e122c151400380b616242e980b10b6217d42f782dd0dbe0a5c2f383b3084a01e40d7860321264c1c35982110412083c117800306520b5c51687db14010b5e16e802b07660b5c0aa848b027e0d2e887912b227a4d34872432994821f6c5034079802a008c06283b3084a016c2c485d30b6a0a5c2fa85e700f21acc1be81b10422083c760824c85af07ec14ec4970916251a0fdd0ff027f1afc16b407980b616242e985b50c4a06c202dc079053a1e9c01585f50bce04fc19481fb046a1abc02d8088865317d42f3829d0b66174c2c386af0b0a04fc03c85f91292252c4a3805b09161d2c764413f802a0a741828023052e01e419485b30ba6161c0628585004e1f8c515899b144a28cc24b80a91fda134409f8fba86530c143d382350bde179c330801d002a008c25580c5001101e614e83050f4e00ac00e80150046286c5148a3d0f3a265c1b5895500f212ac11a8a23018a05dc8c280a913d626b203cc955060a265c0b8802b143616cc1d98015004610942e980790b0a161c5178a23018a02a424682fd1fda3f8c41b883b0996209c1a5847702110c160ba858b02dd0a7618287d7053a2912182c29d14790a8e06a9040852f17d42f785e707660bbc21184ab0546173c1828297129224b44aa8175046a05bc3d286df12ba1abc02d86bf1e110a5e1d982ef084612ac15183050636173c0b78297035a06ac4c789970fbe267a14bc2ef05460ecc21184ab063608d43d285cf02de007401180eb053a17d42f386af0bde1b7c14b431b803a00549398008860b0ecc1778423085212ac00e802302fa247c18287a5001208d2182c3b305de108c2558429004605f448f85cf054617d42f785e70d5e0c1418d823502de0d141ab80010dbe09541318ef91e12376c37889d912a90c6e1d982ef084612ac214802302fa247c00e8008860b17d42f386af147a28944ac80a9060a08d404486f91ba10c166ed86f91ba90bbe015896e85bb162496c40d182ee034216bca0d05262572151c3b30962108a14ec7e30f9e290214bca45135e28f451586bf01aa377a131c26314461a0c4e242638cf219ec4de41fb895625020f5c3932481069630682a282db08e413f410f8472019a068c5b50ad902c600e802310d500ae01583e503d500ae16b83b3021e06fc0fd82630e1e1c34015831b041a080c18283ab07da1bac1d9801521b2445c88c80530c16098431788c50cca069442a8857020203ec058886911fa3f9481a82970d9208bc7759284805707ec1d9810f037e098c386870f0dd60b5c06883e5006200ac103830507560ca41f68613222e44640e782390cca212c17788690f5a0a740b682dd140500ae08781fb076606fc131870d0e1e0b5c1f683b321b2445c88c8053047200ac4624329856607ec1d9810f037e098c386870f0dd60b5c06883e5063e0fb40b6911722321eb433282ee86370b5c08783b307da42aa175c027002a0edc1758142860b0b5c08783b307da43c216bc403021d06fe2018e34821f0344087853512ed043e0df87ad0766098c37581fb0bce00540118f7705ae1c3c38690931f223e4c33282ef1eaa080c84c8f631832043c47988f1018a3c82177c60b007e08e449e82a2837f06fc068897685d7138c2c8813c837f07ec06883e5037e12ca16ec7e50fe61f645048a4504cf0cc46ec41fb83f6099a0dfc43d04c61bac2f383b3002a0ed42fc83b7004614d47bb82d70e1e1c347c88f930c5a199417582b3037e1d2c264858d235604e423182dd01863d5411781d1807e07420dfcf910c1610f40df8eb11f2a249c51986850e624532175c5e70bf21d340df8eb11f2a28cc39c89f085af0ecc705426381a20f9413184b904cd098e1f281fb0972034613183e901a10ad62008f7881a3098c0fd83b301a20ad46c88234856b098c0fd83b301a24ef411a426387660344131823504cd09c65148a2d0fbe280211ac3b5076e08d2133c3b304ce3ddc1f38f8284cf0ffc1d983ed2211) (ReplayFast.packedGroup 6 0x3e921ddc00310410ede0018892876b000c2ee43b380064e721d5c00327250ca600193a68637000c9c74131800604c2182c0031e250bee001852285e3000c93742ed8006486a175c0030f71051e001814685bf000c2fe4029800600a2151c36d05e10a763d587a50c2a1aba003c0071daa367c1f98ebe84970b046da42358002361c11c8da28047008c76c416f800208d40b78e68846b08e411b8dda82df08f46dd405b897e14dc271402b869e0d0416f402780224a9200ec7d90fe6343a00ac721183d000e001802b12ed000e00a805b000600742e382350361005617680030b9a17442e39167002a05dc013402b803a00aa00ac01518d605ba0dec5b30f8900ae01583aa81a30e748df40a3865647c2046c3971cd902061c99180803b0074040808d12ed02161cb87c6810300741dd4023800208e4002401d8006173400185c7003a189433a87a5005a459a00ec0030ba200540d692190006007401185c701d6009c8b389730102021476e84791bfd020600a83b31d8e020475b4027804600740758027145a1f3c5154027802a0ecc3c08af901463b6a00ac1bd12ee00540d7896b004e06f44bb8015060a1f544c24027802a06f44bb80031302171c11a4015837a25dc01383b5002a12bc2c3824b08ba1a946dc4015853a034400a8a25037a25dc001831b0b9a05bc3e78a2681a306f44bb85d100050056175829d037a25dc00185f50bce005401185cd0b8e031415186b7137e459c06880ad2771034606884451bb50bae14e81bd12ee000c00a802305d617342e380c5125a0a8c4cd85f50bce1adc4c489bf0d0602ac6ed916685d706f44bb8003004e005401185cb0b8a031449682a3131202ac00542a3803a00248b3834506ae0004126429d837a25dc00185c70b9a009c00e801500461e94460916701960022068c0030ba2000c6e48dcb0b9a171c8b3402b8056034214bc26f059906f63ec81bc84c70d1c54241bd804e00ac4c2418ba1f60fac877413f86da0a8a068c7f30fb22832046c02b0fb22612013cda5004e023409f8976811b009c2428da5011a161c1258ded02dd0236013808d144606f44aa408d853a288424e894880f347643e4402781a2009c6d283df002a008c03c83050316030c046418b8b120f541a1919280f301e414b40d19b4a01e40c580270bea179c35983df01a20ca44bb40d1875601e606880271b4a0f7c2fa85e704c601e431283bf0d6501e617d82eb1b4a0f7c01380d100f2098c1b983970bea179c1d985bb19fe4ba43598da10a7e3a9427690190a2628dc0d384b721164e34836910d21c60cc431a929921f90bae1ef8da5004e034403c826306e619d485a897705d6149c1e98413076e19f441988d91452105e2cf85c288271fbc4e243b7876e4e1c3a78946876f265c33e899084c736e4209808d8f4e16cc2e685f50bce1ac41da916708c602241318a3d139219f45124079876e36943d383df00f202342c78ded22490efe1ef83298ba20efa03cc0d1004e36941ef85f50bde179c1d986b11b72105c19489770b0a14f403c816f0cc217442694417876a29a2209c32912ed0ede6d285bb0b660bee0d980d19b4a0c141dd402781a20bec1bd8da5072e17d42f786e30f4e05d4111835b004e17e470b83b085f73694068818b860a0a5a068c5f50bde1b8c6d280150046034406283b70826062c17d89768317105c6d2818b07bd105e068831a88273694068841306360f52209cda50bea17bc37180d10046005406283b7052d0f562c4816e876f088c1d087a70bea179c01385f906de0c6c129835b0d5e385c7364297875625da068c0d11b4a0f7c1ea83b50b0e05bc01685d114f503461ef85270bea17bc4cb80d112ee15dc3f28a3d06fa1b8c514859f0b8623644548c09044625544cb80150046031451180a911a219d412940d19b4a0f7c514801d004625542e680d101d603440b789ad01aa17446fe408d876a0edc26d84dd052d00e601c808c881f00041ab8345049d0f7e4be800307ab1fbc4bb43d38fde288a1dfc5f50bce0ed46dc845d08be164c35843ab8fe61fbc5034329865225f217dc2fb140e1fb451e42fb8fd20bea194c7e9130104fe015813f092612844a442fb8fea2822177c38702a236ca175c5770ae2264a0acc5c31156236a015c7f3005503b61d0832881a305dc1d540b1900a236c2e1402b87aa24ac01585bd037606e438083ab0b2e0f4a015c5bd0bce007400a802301620dbc1b8836d03c603440ac80ed0056197c0d992e925260972015c0b106e616f401585bd01a240642a1416587da40ca015c02b02c9056619786d903e60d42068c01d0bde103c36c91b701620db42f3836f002a078c1d7801d002a0854109865f011502c61cb87a70b7a009c2fc8cb71d0a385c380835b081e1b6420786bb0662179c2fc85bd01621d342fa8027003a008c076822d02b206a40688163077e104c17d852707be0bac17744138aea15cc512440f872e48543e385b717c10f7e1d983b70a4e0b442db851c877f167c2d189aa85f7170c46b9199077e26ac4d489a501ae37320acc5e70bf21d3438082fb03660eac974825d17c2144c01584e702ca166432f815881631c042fa8023016206cc1d583e30b1e08b451b838287bb20f42e143d78b1a13a21eac973092a24aa1e9c7e514110f061958dd8877f168c4b8896512e6)))) (q (q (ReplayFast.packedGroup 6 0x6c21e845908ae0f9405983210762157c19885d30a7a004a059c30d0d020dbc7138009004a172c07c8675005a071c30580a103820e4c1d680b3083e32f439782e10b810086186836f1c4e19d401681c700410096186836f1c4e19d401681c7035e0086010824b02dd008601081b50c0a253a009c5e90bf61d340098025027a07042fb842102aa4182004c1c503824dbc00446af86f21d4201bc08f006d1a0634086af12fd173e2c285ce8d5f1f9c4b446ad86ea22ea342c4bf0a6e147a340c021125119ee0eb88528a431c64334871a85b3086c022821484b70b6412d412d834a08e4290410d821a04b233bc09708a242f2339c58f0ca1195e1bf88f88ca3185c30a87b28b9f14f42e741ed806607b20b4c011001a05a2122c0010489105e1c38416874f049c1d3412b807a04aa070c64101c108761fe821c838716140e1464b8e1238aa22dc53708b518de1b791ac81470e44051435786920d5a222c45308890f5634c88ce873321741ea42f98f4a0be2180c399060118c60ba8a8a855705e4155462d874238b2165c001059510561c88d48853f0df414f435786ae1052115c5b7240e08ac26e46298b6e13743e446238b6e18461b9839709c11826156872c89c3138490a45c9844636220dac37d0369071e0e281c70f4e0e5c1ad441f81f2255c1458a3a87371e94673435f87420d6a059c9e313be1f444f34037806e02cc91a43218c460022189c32105420d7a0dac6a31c4d032e1be83128043107c3d2802106fa032c8b986230369032e1cd802106fa107c0e080cb075a36a403e85c9051625ea2e4c39313ce1f744ef40cb873600841be841f038a070406586a304aa424c2e5439b80420df41cd841f0b920e5c0dc45c980420df41cd841f0b91032e065807c8b9317240d946058fde1f6451f40cb8196282c3ee8a048be30d8c17e441f8c0a107c2f881af12d117c630489690b9617c2304c41f0c0b230401046018e1609e22f8c1c503820dcc126800880b7161402d4569924a2252275c4bd04910e6e0bb839a882f0544275430d804224a216bc59319c1070e2d885370ba5032e3fa87e1147d008606582d7061a008400481c303620b6c30187e712fd070e169862907360a342b440c7814e05fa010c1c305ae0de418680130042105c2cb8191018e0de43f88c1912f5105e314800903620e6c20b41c392fe1f9c186401b8be217a40e18013003607040458661042d0e6e3d383a322e50b5e16b80cb00120cca16bc2d7061b00244b442d781960b5c1cd830c8bef18444ba430d8fb6260c00d802125d20c3453e439b85ae0e6c0e181c504ee105c36c841f8fe225ea20bc7db13050d1624a841685af180449a40cb85ae2fec004896d0cbe032a16bcbed0026006c411423d8b2e0b5a065c0cb0c1224bc1478952819724e450282911369002600480cb12520a0c4b040cb8726258a004c0cb00121e9c11e824b8fca1f3c51c423d8012032c3d287a702df290c3ec8a348197032c11e80090f4e004c0108605035e030c0b78675068a092c3e7895a84971e9c12587cf13e5092e0e0841f014e32f41258dba883f1e9c3e7899c868b1e944bf40cb80121e94065423d80120d146b840cb8f4e271c3e789ca8013004c0e2801b038e008411e83730b920d6c01680090cea42d4065423d847a071400d81c7075e107a11ec961047a17da20fc35b02ea3354004423d86e20db420f8cd50bd217ec0e0874d0c5608f411c878b1f8518ae11e82391f9d17de0e281c70c520d6a210c42113de1ce451844218e6e1cd44f6441f925200b48b9862b083e0ebc5fd441f883e0dc41b681c108420414002823712c1108610880130042030c2fb85e9003600940e0808b027a0f9432f84210d623f347ef8ff7200a3efa20fc01300360ebc20f8bfa8c570ebc5f6441f883e022a314c013003600840ba80c30011188e0e281c706de389c6f6835a8c23259c093895e8c1b17dc2f481c503823884357825481f30dbc00981c50382008407c8e268c1726644ca87d1133918261468293138518160098025035e04f2300c39919d517f60be85f9832606c22fac5850bdf12fc27245e79c8a34ca2eec72f058d175625585d28b9f12c42e945cb802600840618c091c4117260ba87a506fe45ca2e0c9670e6e25fa2cac5b323ad15a63ed89ca8aab1a3c2aa91bf0aa215748c983410ce5155619e83492326155433945578826480a291c7670995122e245891487c33a041f08f2f02023ec2286ceef151e2a5433c8a96894f16f428684a717791436249849917690f4e13d83d304e913e65018ad889e709ec7148134818b005c00680c489e30544191875b070e237a275c5291b6d13a61e3852f2239072e0e582fc8907169424883c7090508ae115884c89c7185c8cb44e188d21f2226ec7670ec20b7a269cd2f002248ca268c5a3154913362d98ede899716dc3e2447786f21eda239c5b30b121f2423491be86a7253485442498afa049c1a941ef8062014c75c81ee848b0914124835a88d319048c98669028d0a6e027829a88cf01bc8e544658cd2190c16f445b8b622372225c5a3194a170a223c77311761db2222c66b012e10ea001c0031bc911060018922884b000c47a4135800604d2211c00313a1106e00189a0882b000c5094413800623ba1efc00320050f56001841487a7000c9ea43bf8006) (q (ReplayFast.packedGroup 6 0x88c126459b892a126c684445d8fca1fbc57e43ad8fca1fbc62b42db8fb21f94580425b8fb21f9462d412385e20d6a090c12116021fa457f41218fa61f7457e41138242048c08986e10e4a0dcc1ca83b107061a8c604800907c64ba4066864123ea1b448ec825d05f6187c54f415d8662378a091c7ef17b504862de80090365025609086c905be09da004c6e100121c942cb91250c060d2c74e81af02ea0dcc3d28e8505b646b40918e5304b60252091c72500121b841b982db07263a142cb8603069606bc0ba87a5047a4924091835b0452057216dc6e10e4a00242cb834b14ba2d2c1418b62812b0b3c04a815d82ba044c5ec415d8e4a1b841b991ad0b2e449434786030e9a0a640ae863b01650b3e1d683310e39091e17d829882bb0a6436c927f0e3218048a9821682271f645ef40a5803200340a140098e4a06bc52e87150e4a29740d7807d0ede297437087250e9a06bc2cb91250cea0dcc742807d014a08f405083970012166c0ae82cf01aa1174123811305b638744219151100a235c2e1854b09021bd45ed445d94ba1b843bb870b107e302445487fd1771091e301861b0b2e05d43d286970bb2091c010805c82bb057403e42db8fde33f2089d057052231c2052c0a50e4a06bc3af40a58e4a02941c98189035e1b842cb837300123a24892855d0c361db492481130d2a0b6c39e86b7060a117404283b30c5a12e431d8277042e021c114813085b71b842cb87251d12023416d876d0226492490091250c36297403e83930e9a05d41b987a50e664e243a885d500423a64137826d1cce010c0a180190422469c04583e5059e057406a901b1f66411c81390350e0618d44d942cf8fde35420aec7ef18a9044e37085970e4a3a241c991250c3605d41b986b30db6057404282cf0226199c181c30323591db62cb839302ea0dcc3d282230c6e0e6c01081130ed91dde2688b628ebf1dbc3af40a5814a29743708c090e1502963a680ef14ba029439281af0e2a1b842cb84b71d1201f4900903b0fde415a3b7c7ef0fb2358a3b6c1751c2e0e6a3afcd610fae357a3a6c1a90e491cce1688bd88e2b405438a8d5e8e630b7c38b47258dc21c943988a5d11822e6c1468b4a8e632f6c3f88b9a8d7f03542d681dd0d7e32d2392cbd90fe62e6a05dc0bb00511c5624b8d4e8e1f1aa434b805c8e171c2c667829118c91c2e145828319211c1e1b181848def168c37b46fb9ada20fa37bc59f18951b863708bdc8dcf0cc40e982a28dc31f9c11d46c98f5247ca33cc223116d0a9e17d92e884771b2452e8b9b054e08ec37381af0b2a06b458b8bdf16622f140ee883f10660c5c44a80a108422d2a11dc2a717361b2452e8bb9047606bc58b836b0b2a2f7c0d68b31071e1bda11dcbb917361b2452e8bdb0cf206bc58b80a90afe2f14468823b11590a9e5cd86c90dce0a9c3e78bde854f2d8c52e86e1035a2cc4069838b035e2c5c25784cd02a62f140778755120220fc4208833100622541538b4a8dc329745b181af162e2ee4370836b07161bde6308bc48dcf1f8c5ed46e1835a2cc2327c36f0d4a18dc111871b041a093a279c32f1d0a0cfc254446181aa072a15dc57b0e76356a153c52706de1a9465b871b063e0844327879b0e5e1ebc6b28107207d077e2178460825f347415d81088237088c1bd839f02ee21744c581df05be09ec279812f13b60a9c2b2811a8da7030463e46cf8b3e2f12223c98b088d1b265ec87e517b91b0e2cb834a891716b436180dd2152470c24546c78b421224362c4312152037436388e08c93088c1d086d90532460420c87290c920b848b846818c8e1a02360c5b7097e163c3d287b323261d0c19e8343076a4e848df46b786e60c3232cc6590e351ac634d8ea48d0b163c08687b28d03469c904806f04b913062c787b70f660cfc353869505f60ecc26083048c53130c4e9430f85420c8c18745558da21552302c8fb097e16ec12e86050a3d188e2dc81c5034d18461cc83b509960e8432186e28c1b3a740dc460b8daa148a302c5250a7245822fdc4c502b604bc98845f78b1e0eea2f4c5bb083d17561b986950165172e2d886848b834a7443e86d50379157e1d083208aaf16242e944f98e720922270ce9d18320dfc0d844dd8b0e17521c0c75b070e05441c0447388e6035c0698c4e88e7331c06a8c3683df0bdc0f744699ad21fcc6b487e50fb2349a121c243059511963f28acc88af10c40cd8843104e201408483ed08f91106192832316dd10962c487ba812709cc0498aa088431a948c5441f872e0dcc2c98008882713e466d43df87be34ec3f48d4087bf1f743e88d38877f2dc458781271751002600484e08777002430843b78012188a1dac0090c5108ae004822a876700242ab43ab801211921ccc00909b90ca600484688643002423940038012000a18dc00912210c36004844085f3002417c420180120802182c009084904d6004813485f7002420942ed80120f7a175c00907310b8600483be85bf00241dd424b80120eda0e3c0090769071600483b2838300241d541b580120ca20b7c009063504c6004813082ab0024182414780120bea086c00905d903e600482ea816700240a3405d80120b7a014c0090051009602e930080434c343db401b9b1a06e2009c03b02190026186822f0d0200241b78e27004a00842e580f90c1a) (ReplayFast.packedGroup 6 0x742de807521da12cc38b86a303a91ace00e807521da0bc63ec87ef17d10afe6b3927484b71fbc62c41238b3e245203ac01d00ea03bc1ca8d6704620dbc0d483b124ea048c031820b05e20932091c0751ace007407781a924ea16f41b7815d072a3a1442883b10b7205dc118812325d2304470b8abb0dd2190c29284bf0d660752091c36f1d0a190442e87a10ec202ec36880878cb6017203ac01d06de3a1403a8639057e1aec00e85bd010e096c374822702450d66207836f11fe0ec2091c01d06de093c2de820d0762378c1ca812284b70e5c368865b0769021e207881506de03c4371839706b2089c1d8872b11fe021a03ac01d06de3a1403a41238d86096a03ac01d06de16f403a8de302460d6437e86690d3e1a8c414c18d03ab1f943ec8bea831b0e5c1da4123803a16f41b7807502ba378c40a8087017630440d9836f0b720e5400881a71c2e057c3ae800103aa048a05dc3970da206cc42683b4810f20541b780f1096e16dc1cb87c907c20b0c3c34075902a1aec00e85bd035201d41ac86c304b60dbc3d385b7072e32dc3e486d50da2082c3b082e10e360944259818d010e198c05d435986de03c41cb83b11052082c4294075803a06a42de872b0d8601d41ac485da2ea190496543598d76096e12d85a306b220f421184d1108620146e6885b8fb22f3203ac01d0b7a1cac3d385b7072e1f2436a86d10ec20e6417081d70e361d7410b8251096601d431885050851215e3f28bbe8e5720541b780f1096e1e9c2db839707c20ec4414863106621cac55d4853844e29d2426c9050ddd1bce02086f2907b2efc3e78bc0905b1f64316482b8fca2da2414c0f1015e09f2411d1930f6a163c9c448218fde1f945f346c18726088c1b782b122f2020420c8cf883eb088c1b786c0817307ac0fa80b8902b00b4079880d8cea2bea3fec73918a51fee30a8e588f1b4ca43c647d3a05603dc7ed47b981f6410a3d1c09b26fd1e666028ec48f2740ac07d8f6a89cb07546954069897e1394034808a89cb010c272478d8f321b8a034c06500d233ca3c0c70716f5182626186088a3b398428e4765892a126c66f46098eca18223b6c21b0f72084a3aec2171dda46da37ec20b0ff60942379c20b24f11bbe0eb82168d83462c3d1824e8b37034c2cd4011803e004411886228d53089421d43df8b7a0f7c69e87d31a7d195e3d4872d081d15762a8855d08c5159e2b381368c23184489786f3226d184637786fd2261166e06a8cc88acb05e48e744cb80c620b2232c7190a421ba2211c0d301ae2cb220ec5a307ba13421accb6b0fa62da20f3c2530c3a093209bc5650e560d6a04fc4c30e562aec02e401d8b7a108c00e8ac92032027c3518c630d821ff43f98a6b15722b1c1878aac813f1fcc232401d803a30240db401d8846027c3f981b70d460e0c1ac8d851196424c39f856f026e007424d87d91806346c68a85310b3e170c46b88d91066079a0dbc7f303231f945d040b18162373209bc5550732017436a84ca813f108c30884230b7a11a42db91d70fe6195c3548137013e035c20e81910d7606da20ec36506c630020c8c59f0fca34340e58c00813f16f404f81b8826f1f94689409f86f605d42de84690b6e1e9c066841d097e164409b86310ada06443c0809e883b16f4234901906661dbc3f9859b0d721db464791010f2612cc3c6841d1fc204047b846a98fca32ca32bc7e519b11846631875c8847108c3f987ef15950a5621880dd0529108e2118c0909431fcc41144238b7a108c3f9881d1046163c14f81b8884716f43f986110376208c40e8d0b094205d46c6909308461fbc40646118fe6207441185bd03761acc1be90190b6e1e9c0ba8d8d0b2e424c32b856d0d5218441cc843b088a149400b91b1032120364068c4310422052411c7ef0fca348a410c5a307b920763ec87ef1a49205665884d1188520362988d168f8720343e18c40901b035406b8c2e8d2f16dc8eb44238b6e1a5c35484230732481a405c55311391ff61c185550c1605ba3fdc04124f11fd61138c308fdb2ba42448af28fd30e6426543358e923b12001c5930005079e2bb81710b3e0bf42188181066a079a3e5c30504551f0e0698cae8d670df42a984c30f6e1acc8c947b98c3219823c1c50f0f051e8e02492748e1705e46fa40b98e1602e4014449988e2296a249c49909261224572449995de126457047a1815e4ca43ccc22704a50d7e3d3822306bd1e4e3b7833322091e3e6198a528f1b16dc3d392e9019a141431847878ec21e9c3c382b115760e623c3c5e10bca178c158922683df18cc30981ee8f0723ec8b0825c8f030e8c2db819f01360c44302843b197642e455d46578d2e451c32b466f850e0a4c5b343118cde0c423b7c76f0881027e12e809f25d111062208b7e8ef702bc8df476f88821dba3bcc1d3229d1dde66480d518711dbe1938b6c8edb4a5466c873519ad1d7e90f8a568e9b154c8f247338a62296a396c6ab0d320172385c70b00511c5626187210a49135e39a84d68943128424a849b1a85068610e9382816b125424d8d46813f0dec0ba815b02be06840cf81c5022e0bc405a809e87ab4e8c1ea470b85e2493a381d2c322c2460236cc4c30e59198e00f84c50cc5003e0078143047902ee05a80ba8d671aa43a846358d4645c2316c53117ad176624d8bb48bab))) (q (ReplayFast.packedGroup 6 0xa1453041218b6e17dc39983b70b2e124c090859f0912170c46c88330e9e291a1ded019003a2a245498a670fde0c3c54a8493150d071637a8703077a07140d486fd101e1a0c53147038fca2bc237ec7e514ed1bd63f28a968de71f6413e8283003a2d4a377c7ef18151b8e3f78bbc89171fbc5a7426989162f3205cc0b904d10ae61b486830f3a1d3c0568831106e32f4440886105711b7e3f28b368d8f122475646c58fca2f2a1dec5a307791b063f28b508d6705c441c9384813b2d1c3628b2081370dcc3d285b9072a05dc25f88cb0b1e464c3db856d0d1e10ec04d809d1b821c72354c597076d195e2bb856f181a0edc6074653892631a2327c5311691191605589b083c31a7c0f046358fca3562318c26504c24092302cb7521522c9228ec51d0a35166632987188a7302a40558bf48a6b2f345b590a916710bce29a8531175102e6179833a8103020405c41238912048a288c5110f0508ee3d6823a8943128490744e586fa18d2089c01d022504ae307812a898b0cc435c44b78aee170a17cc37f05f1124e2aa837908aa05bc2a987b50d3607041cc89d2816b02d43f6445586f205bc3db442189162e5a208c281169d0f7e3ec8ba281971fcc06542b196761d3c583429d9b1a06ea0f1c2270769051e1bc87450f69032e0658b58826f2c343f7901925d203345cf8b7f0ece1d8436881c10d0a2e641878b6f06f205bc3da40cb803a294c1418b40817f1d645bf401b803606ea05cc0b919620a4462e40b985160a0c63a408185261ffc1468c6680eb30b45a0828316b101260f1804b009208f201cc215258a086a00ec01d181201d401c80810d2e0b6a040c01d181202e200ec07501021a5c00e80390b7a0a7400e807500720dbc1c983b101021a5c05f81a903ea1a8c16d40bf83d607fc06582da810300e40409019017d020600e8075026e16f4380836f007202048fc814706be02fa040c01d00ea00e42dc81a9017e0dbc1c983b10f9202041af4137803a01d42de870100720dbc1c98223242e07ac322813706b2262c387845c826f07ac90b864506de0e4c1d88223026e07fc2ea88530dbe1e9c2db87c906be18c4040423182c21dac30240bb805a203406f40758176007403a8231069a12fc01c85bd05b61e9c2db9215013e06cc34f81d70c62094205dc0390b7a007403a8231069a02ec16d429d83661b0c16d4231807208c413ec7d914c9091631e851a8463007403a85b7242a027c34f85bd1a52196c0eb80bb03661b0c35c8620838b1f9454040bb8b6e485404f869f03ae094432d8d2920320dbc65b81a901761bcc36986b282432bac55f8a71061e2aca05fc7d9048902e601c845c80eb00e400e836f0b7a01d46b3823101de05dc2dc839503520ec469480b9027a03c409084bf017e1172090c5bd08ba12640908c09096e124c37a906e82431f6457f40758b7a01d40d985bd003a01d405c836f1bc634a401c81770b720e5400881c5097e048405fcc09017d071607885bd028212640908c09096e124c83790070dea099455340b99a520dbc74285b7072e1f248df81b30e0200443c340758b7a0074694836f1d0a00e40d4807501723024090407582ea0dbc3d385b7072e1f248df8767038a131403a42458fde2bfa05fc36f1d0a1e942c7856d224a1edc33586a9059d02e612280bf01721f7457786c715c9091653f87dd1505039642986e2817f2a9c3ee8aaa81732bfc5798a8309162ba203ac6310f1900e601c801d00ea18dc1c9822306de16f420880b90b92108405f805f0cae06cc32781350b72114422a870a8173007403a85bd00721a5c05c81b30d86075205cc01d06de01d431b83311d0a088c1c985bd0e0204dc01c84110b7206a405c80e5033e07d4351869305c210ec3d4835b0ada02042cc874d0a4a14e438140b98c6e1a5c0f581ff0196075201cc2b10071017e1b78223017e45f41c9921703d602e432281ff17ee214c02e40398b7a12dc00e8075102a18dc1b786ef0072091407281a900be247c10585d4848b0e4c111836f23f2051c1ad8001081e0a7472085d4828f18dc198836f1d0a0e4c672827d0d81017e00e836f00ea088c2de84b71d0a18dc3778815072606a40fa814701020d6c122829d00be085a0a3d2e905e100e600e836f00ea0e4c11180391b621394045403980ea00742de84b70dde0e4c381836f1d0a214431b8331102a088c0a391f907be0d7c1ad839b0072103a1efcce50d8216dc9cd4147803a0dbc03a82230b7a12dc74286370dde21441c98703102a16e40d4939b03ea02041af835b073600e614e803907bd0206198822306de1ca467282c30baa079c0ff814701011bbe1b788151d0a088c1c98637066204dc90b81eb0c8a08140ff83e110a61b7c3d385b7038a18c4161409f8da2063203ac075013e0ac4369c6a50d1907163e48787237d027e03a86ef013e00742de81b318123624369822703ae20a204fc01d06de3a1403a85bd02ee16e41ca81a9076205740e286ef0d4a103c38987170cb61954106809f22c60942377c0750563302441041c586de06a40ae8395002216e40bb8e850d6603c442e8c110d4a0ac42078cf715760d6c37482250c8607149cd46b386de0e5400885b902ee3a143e487610ece241467287870e5a2aec67b818d1c12196c3774075803a1acc03a90ed0dfa197c6c081d48dfb) (q (ReplayFast.packedGroup 6 0x2f1a010cb4d06c2079c24e871317760dcc01083e303522f9452f8b19015a1e7c2c0874f106e22ac7428b8b05420e243598bc704662342010cb3302e61c4c24e81e706e61e945a6836105660e4c5dd8a5f0e0206cc05585972126180c33a869b0d1e01243a68b8b070e0a7c150813117ca2f443a8879f0af2008410f888b115a167a3a6c6bf09391c4e5b28b4d0506297a387c759071a2f1a35fc3731d09195e5bb8a0314bd127632b8b9d03ce12740dc4657973a297c1438b64893b0f8c709429f8d2e0a7c5ec439ba2a242a45e3429f84e2105c5bb88cb17a1079e0f3849c84d30bec3e641e783ce0a7c32b839b035e09a45de8b1b16ce03e45f485810c4a19d40d68b3514c22544054883f11521c3a134c0f90e9a195c1cd80f9035a09a21e9c27114b90e6e06c86250c360dcc2c487a50726088c31b80bb073600840d683d323f2385a32bc6bf169e2ef4312867514c202ac0d78b1b0cae160438946bf81f21afc3a6c7d717811afe07c81ad0e9a2d4c5908a4b0d7e2d1a3a6c0f90fae198e1488a6484d309a43eb8b3884d31f5c1348b6a853f079c14f86630e572e7c38ecb4f051a2982331c6630fe22d6433ec2851681198e3f88b95168219f452980ab0e3a2c342c086630e9d1c763f88a53172a0dfc0d5855f164e2e8c35f8b9686fb0a3c1498a4a853f0df414f86fd96ce2e7c1438a60853f0a7c3f88b9486fb079c37e837d173d1c4e41b88ab0e1f23445e4437d86fa157c3ed8be88e0703545e446fd83ce0df42af829f172a1f7c5e046f5a24e100c7c2446788ce1b8a379ca530fb62992371c643258609e214fc29f0c5919be5c28325172d18b63f887d717450a7e14f81e6884310845ac866f14991086144828b14a50a7e2c4829f06fa157c31687f1084118b63f88b5888431084593459f91a22f1a0f3c1e7093b01f452f41e78bbe12742cf85df03ce12743f18b4f14c206bc32b8837115618b2056c0ad015602a458240ad948e02b452541e7893a079c2cfc7e31779079e0d786e30b3e1b8c530849d163635fc418915103ce1f3c5f4459f835a2cd20f3c1e70b3e2d9a371c7e309391ade0d68b388d0706b45244649835a2ce40f3c1af0c6e02ec111836f243213341af86db0dba1ca402e81e70586385a24ec49d17d62f9c5df8a63035a2cdc35f8bca893b2f9c531849d05222d4224ecbbf14c61274324828b16d1199e0d68b368c930dbc53192190d7613343d38bbf0c6e088c0d680bb060e2f2c59b8649171d177e2ef87e70fc62e7a331c837115623445cb4649886238742d680d511c118b64698bc88bbf2f9c3f88ba08b3f42a45e44247848e2e8c5f487eb17d5091e12387d10fbe2e82123cb9f0faa2f9a007d0930d36318c2cb855506fe05d43d3839d08aa091c007422da5d208b43b944558aaa11541e7c5e1079d051e3b182fb0382051a1e7c6d507650f361e683cf0bbd11ce2398aa6888f16f400d422d819a1b441f192e9074605dc3d387210e520e0c1ad822d1206111a155c36f196d003e1d986d505560c340e086c920fa003c116453186820ec2123c555048e1a6c8c944479266097217cc72906bd05be324835e826f0e0c1a5855502de154436a9214816b190422340b18b3a167c6a94095812a1b8c05886970242025604a84a701621a5c04a809b8fb202d204ac2f90136208429880951b1a02543f981368a63026c17c85b9003a20840d482f10bee1a0c41988d90fde2f2458d8bd30b3e14c425b409b81621a5c04d862d0fe62e8a316c09b0fc202c434b83de81370074058869705f206a4331809b0fb22f345a98b1f0b3e1d3c41988d90c5a12da331c69703a9026e3d285b902ee163c04d91250d1e198a17cc2f90162199c358c7d91671199e34b86538fde2cd217cc0b10b7a194c2db83a10cce35e43e482f910411a0e3f786568ccf02c434b865385e216f40dc87d914ca00745a980ab0936168c2b985bd03aa06cc84986750cce18b432985c28ccf0754849868f0c06186c05888cb009204c232bcb4f0e9e2c6a329c8d91152193e4688bcc85f31b6c36e82f90365096e3ec825a8bab0cc48d645bf8dae38122ccc7d90fe631da091c805024504c61c9810d03ee1b5c32a821704f209dc03192b1045204c411e45478fb24712091c0d5024507de0fb86b681971b5c2cc40958fe62072000c2230baa037c0f38001012902c605880cb0a731fbc5b340cb8a8e14e406583b70b2e16dc2fb83970f921d9c80c80b109262d5c5b08b07061e2d522a3c0b1105514e605883bd8fb22daa058c0cb0162152c2b785470ae615d42df86f30f7a16dc90a83b70cae1aec0d48c4906a63512090c7d9178102c6065801d0de616dc1cb87c90ece02c409083bd076e17dc2cb8283203231bc5f98c830fde0c3c3298c84877b0a0c3f28c86824316dc1cb87c90ece485480c8abd0fde1f945728ae70da2124c2fb82f915622b8c1878a6e8163032c379801d02420ef41db859701920a0c058448b8fde2c6a244c7ef182502c62db9215072e1f2480c801d091616dc2fb801d0c9e0edc2cb855906e6126c35d8767072e16f4368809f09261ac424480b10a7112263d381b3120a0044333835b120609742898fd304be3eca1dec0cb0de6048400e81c585061b02058c59f01ae02c2090c5b7242a1aec1cb87c90ece406400e81c5076e17dc2cb83bd0242) (ReplayFast.packedGroup 6 0x2c8c2bf8d7f015220c441b9199104e22ac59c8b2d08464864218848d11a21aec23f81090cea0fb41868b288263230433340b9918202b40b78131118205fc1b5879d02e6064c1b78d7f1062201c8a888630a6a0e548548aa324321b44069838b170a1b8435d8195031a02e434f81d7156d04c6532813106620aaa0bfc13f02620dac0c98d7f1062454429a921920321aec37085a9154611845af413186d615fc5268a65149e296490c8737086216b485486bb107e0d4c4198913026206120b7cb07163e2c4c14f9219086216b412540ad979616b4056412fa62e2a92056ca63163a2da4552883f106617c40c08b7b023a1b9a04ec0490042079c04e8595015a20f45a2809d035e2c441b38a57014e05c42ca8bc10f3e0e4c31280d9035a19d434d868f16560e3c5da81dd107e2114419885f088605fc5db88cb0e7a07dc5b982df04ee087c19d82b7048102b6024802103ce02742ca812f16a602b43e78b50815b06bc5828581149616545a980ad0c4a06b433a8b21168e37c40ee412f809200840f3809d035e02b4097816f05620c060d682fd8f9e2cda158c09d035e02b40b781f5071e08cc1b38c6104771f3c5e542338f9e2c720b7c1af0c4a06b433a816f14922c0c2c0874f106e22ac4688b2c82df0dcc8d68331071e189433a8373235a16240b7858106ce1d3c41888371076454448e88751156347468f80cf029208cc63082b104762dd2158c6250d1e12c43008ba703ee0ee45e1423b847616c40e185d3178614ec1dc8ba684772f14278832f170908ce1c785af02e61e7c52c84310a9e113425d848708de29543e087550eae29742d8853b0a3d05be1c7817306e646b418f80d90e5e1e7c0d78a4716120d8458981dd107e2114437833906320cec1508b0a825f012401081e7013a06bc056859514ca2c7c1b382fd106e22ac18081af0b2a2c7c2c08a650c4a19d4327409d813a2d145ae828314ad027609781af013a05bc0d68b2082df02740b782830d0505be0d68b22813b064c2d7809d046605bc158883122a20e520b7c283071e16bc5238a510e9e1d644189151123a05bc68e42338b5e064c04e86bf03ea0a0c3e78b6883eb1f3c531409d96762d1c1a0809c825f04bc11d81af046602b40fa8389062e20c48a8839521520d745a3439596be2d5c70e8a4c86bb42a41418a58825f04bc11d4341891a292a15cc34114c50a7e14f8a46847706b45908b2305062922097c12f1d0908ce07c8b5304662daa097c1af015a0e941ae837306da07d42c08185106220ec8a8891b071204bc80c823b0b520ae459d83950d950ae655282b914950e5639b8b54857305cc0c9838b04420ae4302438994c60a565b4828316a107d65828b070506291a097c17316a62dac5be822107160ae2024c02103ce01240fa82950b2a2e8c460812e852b165446082c283eb00840f38049118207d45df87e7172907d601081e7009207d44608ba1052a2c9c5cb81ed14a612345ac80d7086215fc0d580cd161a1aec0548d7f06d620c441b883b2332209c48d847f02120e241f68b92852b23045d081ed14a62d64069838b02e6064c4608ba10afe1e743d385b3172e03bc218848d0b5a24041a98295107e210c35d8833110a201464491bf1afe12ec23e833d06922c342c5856d072a12c45c983c708ae1c9405085230ec20b8412943958d762d6438b87190c62111440d42498e7609221c4c5b3061a173c33a8b990e6a1ec20fac02103ce07d40244341891a2f2a14fc48d162507d646081f50fce2da2125c6bb06a507d646087e7050e298a05fc2fb0945012601081e703ea0a7c0248595174602fc097c7cf174102fe0248b4114a602ac2ca8ba30b1204bc58685810e9e20c441b915111562e5c0ee88d1164e19d411c839f23261ecc1a08379061a2e4c1dc8b990e7a1d0c16f824b04ee07cc6ba8207040602fc22090a6861b12c426f412f8b2a2e8c0d5837f21262c9c33a868f0b5e2e5c218848d03ba035441f8843025e22a440288d108fa15e41f68b9917260c3425880ca86032fac58f8bcd0e9e1fdc46941f19aaa07c2161c7db0fce2faa024c59505860122167c73f03810b0e3ed8595051a299214fc59517821f6c5ca426588ce4a72119c28314c907d60fa8b4116b20a0c52941f583ea30b452641f585020a1c52541ed8f9e2e8a0b7c2650f8101263ed8b528043079c24e8021009201545f1816f07c637120b7c1e7093a0084024805517c602ec6e2836f02dd0156111836f0f4a1b0c1a586a309ca0e0c8d6855903ea0b0c18082ce809312745dd8b6500922f8c1198a5f1b8a280c5bb873706ca16ec0d49215178e2c6435d843101ae12346bf80a9039620c441b8cbd0b4a4664413867f17b211fc084901907da01545c5830f03d908ce5dd804917c62d9424e81e700422ccc52f823317ca254442188050b562f1a119ca5f14062ddc5b28b3301a605cc2bf879d06de32dc18f8bc7086216b4854848d107e210c42083531226221440288030d7611f4876808517b21d5427787371ab61e6c33a8f46826f027c87641318892356a024cb65093a079c010836f0d860d3458c838317a21cbc02483950762297c18f8a0316ee25141508e8c80932ccc0248b77026e04fc5f2870f171501261a68bd10d862c640c1839b1061008632b8bbb00422d345f18a5f0e6e1b2c48b88ab11a6))))) (q (q (q (ReplayFast.packedGroup 6 0x8b415f825c827716ec1dd856f0bee04ec04a82fd05a2170c46c8833038a2c141418b06838b0ad42f88b44829f01e405581b71d3a16ec2fb81a9029e044c52d8131148d053e2dd85f71496296404a873305fa295c15c8a46815701e41f1882b015606dc03c831d019a1aec0d4841106c615dc089859d0d8a035c0e582b7079e1b4c3f28bb0815701e41f1882b0d820a0c18e4079836e053c74e837100f20254598407986e20acc0db814f038a01e414c8e9d0b3a0d14849867502762cb459080ab16550d1674e8b03071e0e6c2ce8707106623641a28c470a5a126c25b43458a5a0d121b8c2b3036e053c0e2807905323a742d1885921261aa40048675027609c40accb3f17062e14055c52d0ae602ac0ac88d080f3007403c4299838a06dc0a78e9d14a2292404a83d2838b053c2de800f0365053e18e8859036e0dc40e282990d2e3a148d6831f0dc21d5436f8cd1029d071621881c5105510c60db83711d0a044c0a782710dbd06de22381b6856f14ac15b42db8cb60b6a211c13117a50ae62bb82b888431fbc5bc441f89da0b443ec8b1f09d62f5a208c7e516390fd64508b8521522d5a124c4bd04910f7e34092e880f30e5c1b9834b0d460e0c2a8882300f107a601881e8853f0a7c25040ad8af602b21eec6eb08410d4e2d68352879f215c00041918d3a064209dc13b00010bce179853287730dcc8d641878686061a02ace9d00a90eb683984d522810e9e1ff8f7e833b0a84191819c873715dc2b98bee83030a841918180871f19145e78c2882370e3c1c38b90813716f408d81b9056604d404d435d8b3a1bda0f4c053126207a215ac35d096d06fe73781bf07d20ad2058c5a101610bae11187790d260baa1c0c3f322290d860a282e48273076466e411b8566026c09c83e304fa0d8408d81a907be0a342cc43618566026c2de81350375051e25680cb036a0644398413b8ebe176424a875e82730acc04d813504b500e69618038826b0db42ea40bd897e04ea05bc39f0bf602f409a80b70c45026e09c814700360d8413386b105e207544658e9d06da026c74284ed05a216741cd83dd09da0b442a4857307022e0a0a7c7e5171d02ee05d814e873722842688a50872b2e6420b8b7e87172c9c4508b7e84b71fcc3f78b9e8273044c09c814716960a0c52e41398272096a16dc69d0e3504e61b081470716051c00d80951d3a16f41ca813905b6025474e801d0506151a09cc5b7242a04e404f4395812a3a7400e826705b6025474e882d072a15d42b8828319190e562d18aa522a2235c74e83450fb218d21c5c2f1012a16dc20f801d08ba0a0c8d4425b86c2006c12d801b012a3a7436f41398b1a1d248ce81390365096e1d680950b260edc12d425784ae14721c4c0dd01a62bc21bcc6e90c721c6a0a3c14716a90d8600d82fe828f006c29c8b230fca1f645b48b6b1196051c0b58b6116ae105c5b1428f851e2cea1acc7c31535006e00d83590a710d76459938686b30d6400d8b55045620aa1acc01b07790d062f68e5486771f945bd401b8036293c1ae801b0fe60d041ac81130b3a033435d8b6f161215dc29687e516f617a45ba8b7308620cea1aec01b149e006c1418b3c86b306a45b7434180360b663ec8b7c842b085416c8e0e82bb158c1eb401b82ba006a19dc33b115e0d1219dc49501ae120218ec7e514c50646256865882bb16f41b681a902b9006e18e87f3032216f400d84a0832308ac0c843398eb62b0a194c7d9163d0c863f983de863b1fcc13e87d9050616f45d18d2916a50c4e31c86e885fb167436742fb80824a4215cc6c70e9d0ade1a288af09050ac63528c8a853f0f8c23442898ed21d8c128c1b508bd090612083fb08021bd2125cf85199a0fd47ba42419d223e0a0f1c34903c508ce320805c830f15642b08187191104f6006813c845b0944129861f06921dd2115c14706f203340b586d50459087e350855518321a1419e86d50f8e18ec38841df8dc647220bfc57d02fe0e9c25e80a1117a077c443416f8aaa0f3c0b741f7a2c2474c38c41e783ce130434a86a70e7a0c141d94181874e20240c041e7898e130434287430dba0eca001c0030d2a1a9c3e583990e7e18a2001c5931cca131c00187450dba08aa0ebc6950d4e0bea0cac35b04da0c720c3c3290f91061627e9211114d05be2aa8685021a1a6c0b781c082d7182c24941478aaa11540b58769028d06061b18e7c82ff061c78783a682e705cc8c4818682e7049c39c831282df0bec84f4131897a14a427c40bb88462d7c06a8b2281732c0c0a88b0a815b12f426b40a98b4a491204ec09d08222e7a04ec2890cf901268df87c925ca190405787730a0a4e8a010c379064100060f380210092027446080ad0b2a20f40d680ad0176230400082fd0c910006460836f035a16541c981af0c6e00040fa82330f9e02a4460836f035a16541c981af0c6e00041c785af04462f2c15c80d518c2115c1b18bb116f612c4065898b05c20d62000c22314ca2f345f58b1f0b5a03541b581cb18c21aec1c3841900022e42056c8c1015a20f4056836f16ba06b45958a5701a6486435d8bb52152210c7428b83035e2c444608bbf107e20cc18b80a1100a1b442d980b917720634084c69f199502e620b8483176e173c5d240ad835a23040d780b905fa1f3c05640b9835a02e409891a50d06) (ReplayFast.packedGroup 6 0x4ba2017c02f20e2411c7c7829b218100be38280311eaa416c80d804f005e0b6404190ab0c4e1464863403180fe00ec0188f4080ff1c140e7884f23ba4acc47581110216189c1fc807f1eee14647cb43f9a06a146482643afa24e0014834903b1f06181c14dc03b26160a6a0e5c117061201c4198820702c61e9c1d089db037216540e5437d9a061f9c69e41cb826210b45d7837d1725045e0e281cb0b6e0c241cb89370f4e01c41d791a30f924e3413686db022e27941cc835b254e1ad20e5c30906650716285820707f2081421581cb0dd6071420381cb07f2081c102842b0812103456f81ad0526341a206c5b5035a1f7c3e885571a09071603e81c48813081c102842b07f2102411e41cb840a072c20683710813102496c440d840e0c2403881ff0e3226ec3ae41cb840e081421583f903960c240b385b50817174c204c5870001072e0e581d4880f0c240b343f9840e08141254195873e16fc0ca438184e21f3c3eb81d485770d8c2f342b78306246415d41d586e20904042c0850001034e06982b701ae07520f3d23307c1057608e815c81a7034c06a81e686e301f453040958f9e02520e5c7cf03950d9e1fe83e7206d092e125837106ce0e047bb43f78fc62faa1f7c7cf04e109a63d2826887a718bc8f743cf8df21bc47d043bd94c21fc43eb8ace87771e1495d40878caa021a1dcc3b907f20fc47c643b9a26a0fcc7cf43b7876e0fac1f39134876f444c1fe91208767447c1fe911087371ae40a08499156a418a1c7d0ef07da3daa1c4c7f10fc62e821c1cb350fe22c9a1c0c37107e23e3a1b8c24b06ce101c1f78f7886cf102c204838084d31e9c123424b8496333420683f7221508761ce8268834308740d083ff07ce3de21aec7e318850d3631f920d03790d162d983490446089c3bd92e284ef08dc7f541cd8b1211da0bdcadb197e0a1c6814179a43220bc2664103820632543e78c9682071f5c3f18c9881e71ca496a406f80fa08b2036c0fd0459002e0bd8179020600a4036806f00c60d140e680df01e60e4c1aa8277005a19d40ba855902ee44940d9834d0a1a0c34005870d137e13dc568400b805a19d418681750e36002c94d81bf11690d36016867527750d161c9810302f205d40bd80291cf200b433a83550686093c06280a1076200b433a817502ee06cc312832f041a0cec37f833986722f9a19dc4af0e350ce65308bc9171a2cd458d86fb1c390ca603680ea864f3a74000432186de301a18ec29d045a0c9c07e829886070e6436880cc85ff1fe440986cc85fb3e1c1f38f7a85e30ffc1f690d6801f003c44142df801e104a16cc00f103d0b4600784a4857f003c59942b9801e2d3215bc00f18690ad60078b64855b003c5e8429d801e2e7214cc00f16ed09f60078bd884f7003c5c54271801e2f9212dc00f163109060078be2847b003c5d6422d801e297a0f3c00f1989075e0078bc683ab003c62641cb801e34ea0e2c00f15b1031e1b380c6836f41ac1f59064832b0b7c1ab827a830f1ea43d5805c8003003c000417d87424b8a0acc6a519ed053e1f18d66827704ec61e8735187d04ee39b87fc8263090420283ff0de9048e61883b482431e4c07f81071e55044e06a819c81fb003c50140b18eae0ce2056c00f185502ae29480ac80fb003c03e409b81a6061204ac00f1aad02368b783c280372a0400d8c3880f3166c03c405586fa1c7200ec7770037035c0698c50801f006c007825a8037026c02a87f3001e006c046801d013630ea046c19305fe003e04d801d0842026c0078055803a0b62007c01d0036015404d809518c61aa4849800906ba19d4007808d164a3a743b2815916e60e1c0a885730a5a112a04ac01d0675023600e8a4e80ab216400dc01d07c6006a00ec055003a0bc202ac055003a0c8202ac01d015603f40d486b1212619d474e8095001209f4090849b016202341dc831f00aa105493d8cd102b103f600e80ab1d3a04842b9827d09360254058808d00aa0ca42f8883311b2170c63882d10b1e449433a880f10b5023600e8321011a00741de408d815602341a686c307061cbc089801d083d0236046801d05061f645a940b39cf21e12055c01d03a9023600e827c810b0ea474e81ba80f30e24554402784421aca00ec01d004e16f4250829d05fe009e01385bb0352007403c85e90bee129c04a848b05a20bf4042808d056a044c5a5408d8fde108a042c13114b9009e00e865300f22164013808d02fa044c00e80850155023620a8858804f00743298027114604ec03c8085803a1fbc5c68271010a306c24483b721da38742c986bb1086048c37740858d520022013c01d0ca6023409d801d0fde21645e4801d2032415c03c86032126186c1598397030e0dcc3d385bd092a035401389d7217e03f4042873d0606106a013c6032126186c80c81870f4e079c34a81d70ea214fc1d982ad0d92065404c8027251240ec487823c811b00743299019114604ec03c801d0fde02340048c1a811b1fbc1cb818706e600743d3852d029e1aec90a80850aa21da489280b30cda0c1c046414f979212540a7854b06a62d9a0a7c41d16cd04ee00e87ef14c104c63f7813115e902ae3f78271158101e6410801d80f20f8c0db81a9056602ac74e801d0276053a00ec5bb0bee3a741b980cd25d219041f181a9003a0aac1c186a323ea)) (q (ReplayFast.packedGroup 6 0x16540d6876f05d61a2c3c78039064a0a3459f403983da2e82017c2f30a8a1ae40a0800f01da41d2015c6eb009a07543d6822d005e00ac00380e707ca022c3c2815908be00e403882090c960d4401b4071831604147ee83f11fb100e68e98038809b00ac0d6802f000e039c1f2808b0f0a056422f86a10b2a011402687cf0fce2e8a026cba1051a1f6c64c4045808a2c043ed8acc808b1f3c3f38ace805f001c073802b07ca03fc8e992c3043500ae37584af07c600ba003c00707ca1bac01581ad1d3a0f8c0ea86e104ca02b43b8809507ca150c274402b800e0f941cf817700560c743b7878f05d604e2015c00707ca099439286eb087a0e7c0bb8259008a08b42ca85b5095e06ac3b880b1034e24cc0b4804d011600ac07e833305d6030c038815b02be0f2c02c90de82b7081c1db4071a2260ee4103815a809b001c1cf8045045a16d40d3816912661c942ca80b10ee206ac25783e504ca1bac21e8259009a019403882750446030c07e815b02bf0ffc7c08f2708da023c168415ba226439c7f983c70792477a07ed039208a0fcc79b4045800e0f941cf8177008a0ccc17580fd027316d425781ab034e24cc0b480c303cd011600383e5073e01142da84af034e134c09040458dd600de0ea87ad053d00be1f781d48057001c1f2839f045a16542da84af0ee202c40d391031ee60bd41f990f8800f001c0d581a907520a7a003c007073e37740af83e503be10f40878595035a12bc01b878f0272397c0458785008a117c35081a1005609d410481bb20fe00bc0c54139895e0e7c6ee815f07ca077c07fd381071d00de1cf85b91bba043c2578587035a165400385bf02be0f940ef815b02ee072c3b7813907c200dc32d8195030e130c2b6843902ca00a40db8e19059203fc3bf8f8c82730e7c6ee810f035a057c1f281df000e12bc0e5876f0b2a16fc72f808b03b204e401582c904ea08243bf83b683970f940908785038b1f4c07f81051f59001e0038333037f06b4087c3e30701001e1cf8ddd02be0f940ef817705d60cc40368595095e1a2c00386f2806f12bc0c1402f8c260f9c1fe8fe7046e00da003c39f1bba057c1f28007037e022a003c39f016e01b42c38ddd02ee0f8408780c3087208a413a8207005e001c283410f83b2043a0dfc041042206ec07b80ff1fc60fac7f741bb86ce40cc1f5903c821f060c10382790c96043c0b2c0fb020e0592087c2fd021e06de79683e71e5d043e07f80051eea043c7b041a18736116c649805a8307109c0d0803a82f706fc01d4173810a01ba08fc5010a9a13fa088c289094500ee01d823d035a08f4594811f16e205cc587811103062ea40db8bb301f22ec418b80a114aa22545a1817b099a03e40008595095e0aac05d81c305120c7c3709143170106de00087d7175e3a740db411f823e04440dd8173161e00045d48a551812110c5a141bb823e2ca40b98b0f02222ec4699811d06da08f40dd8b81054a0cac3e78c6d099a2eca0ddcbb10f9e05cc587811117620c5c050823d17662ea452a92190886105c5a18bab0fc62ebc0f0809e823f04fc0b98b0f0222047c08e8d3311962ec208fc11f11962ecc0dbc7cf1761066629b85f4823f08f42c2811f0a6e17ba08fc4cd06da4b543a082a906620b8a088c23d035a2ca44189151023e20c48a88a5502222dc40cc8bab20322e0470e8ba683330db44508e851701044611e8199176203e45d981110fae2eba0ccc11102f71f8c5d7411f96522ecc0bd8a5482331f5c5304111847a046408f85b10a6e044208fc11f0f5a08f441891510dc206b45948a5515462d6c2ca8bb302f707745d34119823e08f408c8173161e00045d48bab095e1cec15b84eb0cea149c75441198232406408f87cf1765047e1938bb0823305ec5c082a102e62c3c1b182b3106a21c411e8323061e066408f81191a6906660bd8b81047a20c443a80011d3a12bc0d681c3188a13c469b417b970208f4418887502e62c3c3d6830f00022ea425781ad03862ca427886e082e700ec0d7823c80772e4c3f887e7175e00ec00083a9176100ee01d87e7176100ee0db83a5007605ec000823d0332054c257821f0a8100ee000823d0332302458781b720322e0401d8a9d197e317c257868b043e029c64d8173197100ee0008c09007505be0b78540836f1f6c5d9823d0b2a1fc45d741998fb62eca0abc6a50675049e21e8000823f06bc1df41198bba036208bc5530ab5044623a80008107020c0db410b8d420002076c25b0532049c156408387fa0f9c833407f895e0002027d0931d4a13d40dd403b850e4f8a017c205040e10b4102820700764b0c11e802f038a16e4205402f861201c401781c503ca0524027875517020c7c0ab887b108a2ca41c38d1f033216b4698404f82c6046428d85b1047900be0e28309009e0814017404f8b6e01c448282570232058a017c1c50b6e081c1d0802f085614643e4402f840e07140278117039600bc0cf81ff06620acc16f859505ba01fc1368a5506fa2e9c24b861080ff06ac2db914f0ba6161c52a80c907c1013e1f2803ba586092a017c1c50396056c0cf8177022e01c40ff83a106621e9c1038131085a00bc16682290052011c1f08a54805f0e8408f8031085a04c430d85ff0566139c173802f01da0bcc16e837d14aa0a4c5c9402f993a00bc1d740318732) (q (ReplayFast.packedGroup 6 0x22fc5e4805f0bfe22e40cb8337029a02dc26e853d0a4e2f4c25e80a90e6a02ac27d871f086610d409283cc818f0dc40748371035e2c6c3de813f01ca29840578b35023a2d3c0a180c681cb03945e980f306e206bc58d857d14c204fc59a80df169e4e140a1c83122a2017c68e413f835a0dc2079c37101d303d480c81ad015b0dc453080f9035e2c6c06f80ad169d03960cc8370815b029c19c409d813a02b45ac40df815e16cc3d380010b0e06c490c84cd0c82037c07284dd0a7601e40748c230ada03cc393872c81e712ac8c340e9800216cc26e853b0a7a149c266875506de0e5c1d8828b1636089c211832b16f1039606f80af0362486426686410f7a4ca402440df815e06c490c84cd0c820dbc3de800101be012433a872d005a0be206fc1b10c6e02bc26685b30002302426e853b01ca002c0f5830b01be0284145833881cb088c1b784cd0f4e0d7c18380f2815f0004604807781ea1f5c3e78be680bf2cd43818a6080972f9c3f38b9e8093000407a80490096338c0d8404b89461d8c1ce8c090f4e05d44e6837b0182117c25785d1068a1ab412a856519d2012c3cc81428093000402481b10182117c00080c106f603d4257834504a5012607a839706de0ec419880f524321334320836f072e017c2d980010b0e012425785d102f203bc05d80e5068a02bc2b3820b07aa380401d8d7a80930c7c07a84cd0eaa0dbc90c83970b6600042c385d326c201dc127885306aa03bc05d80490c7e055c10880870ec201e4138813f040a072203bc0f5099a00042c385b30ba64d8467b9219072e083410581ff02ae03bc024863f015e01dc074405f81ea000460487a7074216540be82230cf206c431b836f2316093c05083390516039c1218ce523f2017a145c6ff005909c65248a5119a2293a124c28b04e2223c5978b3704922c92138c38702a209c2145cb0b170e2e3c1248b6c84e3227c6d9883f14b62d2458a89c117a9089e5c68b3517b60bbc5e941c9970a0544596419b817248ba09fd00d03163ca208dc3dd0df903d60008a6501ea2e8c1468b53181200e207ac00101ea2d4c08d8beb1d3a04fa08dcbcd02360aa459c85ad16d603d45a98271035e2c7c2c18a65025f04bc9c2411b81ea2d4c08d813f8cc62fa208dc271035e2c7c07a8b53179a00040d68e9d16722fac53285ad0b064e1406a883122a2066c0cb811b029213ca07ac2710d6e089c07a836f0446093c0e4918b014209c453281af163e00046048beb06d62f342d680d5062e20c441a863722a221c418f819b066e046c09f82a5058a2df2113cbcd05522ce42d68b6b01ea00041388c0917d60dbc0d78b1f14ca2a9441f8833062e02841298227051612bc771831306750a2e5f48b6b0516299207ac0010d4a2fa4000866316a6302407a42a9835a09c2152c00118122fac09f873716f90a7e19e92fa853711ac236902e852f12cc149c4ad000100e6161803880ab1cac02a8a5305222d02147c15f1f0109ce889818b1f1909b604b826c84df3dfc0af8f8a820f041c3dc415b859e056a068c0bf0da20342136c4510875099609383c2849706b4077423f831238f205cc15101722e3c5ab8569167d08f60368298846703f47c8420580e2076481941f78e4208ca0f6c4af1c91079e353861f0f6502d605a91be8077100c01d41e1880a00ea0efc40100750766248803a839b123c01d41cb890e00ea0dfc49f007506ee1ff803a836f0ff401d41a18a5e00ea0cac3f30075062e1f6803a82ff0fac01d416587d200ea0afc3e70075016602c83d282b707340364021804201b20acc17102fd051e0c3831a827b1f3c68a41398fb61f9c6ac4131a5e63a5404140ff803204f203cc72501f21b8200dc079003503f61fd803a81eb1f5c1fb40eda3261abc3d940e784460dbc1c9835a8197032c07386ed1b7a3e6407a8ff881cf3e6c82880f51ff5032e1e786f10df2414c07a8ffe816f120c01d40b188a219c2056c09d051d026631c85890ca2171c29e86610e121ecc34284d92745025607f803a810704c4216803a80e30f1c01d403788a2136c967402b8d42117a003c6eb037e001c2da8036800f020c0df80710d4a001c01d84ad0dd6032c01b839f035639e401591a7034e0bec6b9408380e2114c22c869d000e00ec0bb85b90105013634e804d0369020e25680cb009a051a038c0070d1a00ea026c187124100ae49981690185001e1f2800701ce00ac08785950b0e12bc0d68333009a01c48e587710a82206404181b508be1e140c1914b010d020e36b86550c9901c6026810f005612bc0d683330d1616d42ca800701ce0f9421e853703ee01c432a865b041a081c108833305660e7c0bb82eb04b2025404180990c1e0f9c1f680051ec200fc49881fc81330844041818705660e7c0bb860f01320bc41ff8033000a073c423884f0dca22644c6812b221e0a5c83240998c1e061c159839f02ee3d7c7a8803f039e211c42786e5113204ac79e82cd01320d5c7be8629118a144c11f40959bf21d2c39188510a49020e04183a72221020e1f383ed1f1501c61cf83e5000e039c08784af03ee00ac0d68333016e05dc175843d00e21b5c139826f0596085c17d93710106117c83f81b513160b5404a83b307ce0fac899409581b6213c44c812a80e3043c2578718809b043c2da8474805700ac1cf8177021e) (ReplayFast.packedGroup 6 0x3d9c7d181a524be01ee42386e503fa231412c8a731f4d01ae79e8f3b1e723d0c030803f034a211c37281fd118a09645398f4480a7014c26a80130422186430a865b0cba3d447bd82c1047243240e8405389aa00f410382110c32196c2ff80510786224444d86e51002036c7a7806103fa231412c8a731eb1014621e865b0026197425a40238ba2004e1038211030a186430a865b0cba00140878013032a069442386e5023619740c282110c32001403580230026185c084810f0c2a06540d2884f1132062c83281270255004e03583c50046149c30c8185000a185430b865d0bc2014489c80e9002641b2028c185040e01ac8ae808d00a2008c30c810f000a185c32e81a5109e4acc44c810300f5014602980512111040e2f085ff01f6000421e83c305d2401c26a8106811b01ac0118619030a084400286171f163cfc0098f4a80d718640c28211021e001410386150c2e19742ff81a100d63e1c7c181a5099e213c44c826480d7023401d90e12252069442386e5131a44ac8b08c9d0dfe01aa046c08d0076062c884408d9eea05947c140238002008c30c81850422043c00282070c2a196c32e8103087a17fc264808d0336067442a898d02f229cc12c81fd221a3ad40d2419da3220f0a046c5ff011a046a0cdc18b21ad046e7ba8f61033607f412c8a728207185422f865d0a8a461c04b80470c2a196c08180c102820cc4169867b0235040e0ce80c2804719749aa915d0c2a196c32e85e10046117c74a91c90c7e040c037419d835e0152081c5cb047d008e32d8615030a008c0ee819c80471e9c3d2840f0046040a0eec6190c2a185c32d834306aa205401687bb049e14320cec65d0bc617840ce401389aa004a0e6c5d100dd072674a85090c7e492c103827925fa48120ccc19914c106fe14f867a83433e2c01d912c833b3a548e4814b04d5066e0cd8f751ec2428c7c4419b831605e44c690d683331fc456641979e6600ec8244195a21a062c7c3412da166062c7ad406b9f06438411c812d00d6097c89591612075061630a86170cb6197403784f5030a06fc0e687e315e1061632d804a8303057c0dd8f7a82f3062c0dd910e82eb1a9c0f387430ce618820b3c28516b10426084911103163e2a0aec1b703c23e2a0a6d12f03763e620a1c1b703c23e1a09fd20d10fa1f32092c1251f22077c7cc412583c200ec89f411d823a3dec0b28f90823b00ec0c59116821f00fc0024109837609ba082c32d05c903ce7b790ff032a43da05ac0b50f9103a6894910d00e6422a06fc7db1ab9028e0fd83db014502c687d817f21dd00be06f802780de02e43ce85bb0f4e05dc000822d01d201b414c8365005e1cdc25f8671046210dc13d82a1064603cc0d483e3031a096c15a85e50d3a160c1c2802705760ae408e83d71c9a0424058871a805f01b4074800101e616ec0d49215005e064404f40f381ca02e2074c0b9009203963f3829c8173298c12080e5009606b42ca80b91741039612080df835a0e2205cc28716d102b6024805f964e0e0c00084e10fce2cda024c0b700be06b406f8595015a2924591804905062c82056c05f000202dc06f81ad0b2a02ec03c8e9d01ca000405b805f01be16540d780b914b2291c52690a9107e20cc05686a503d902b600080b700be037c0d780b9148e29642ca8a4d215220fc4198317014221048c781530a4e13343aa80791d3a06b425780ad00e20a240cd811e8173000405b805f01be054c2c38079099a16cc25781af009202b42a080b901a20f04144869d1cb60cec4058e628173017c06f80b7000201e402480ad0b8206b42ca80ef01763a7425781af02ce0fd405c883f201a403c4198071020a0c5c58940ad8002161c25780ad02a6149c266875524321b543688595072e16cc74e81ad035e0e940c885cf01a201740a3824913460db44c54049800206b43de86a5061a0122072c0010b2a16cc3de8a63052a1a9402481910b9e03445ea8185171d037e000805f1d3a03d406f80e50dc21d5c0748a63071a07745b4884110f204d418c8b7b09e22e3a074c7cf01e9039607a800100be3a7418080b681bf03d402f800101af3a7411d40c78fc62f2a02fc0b7035a012c0d780c700be037c5a880f90155017e05b804b0522017a063c7e3009502de03780c70482039415a83ef047a1e9c05b82b90442035c13d80c704820da43ce81d704fa000415982a10e6e0c8c85882bf02ee06a42dd92e9019a096c4a1928f0daa05c40c0877310220ab4393886d0b1a15b40ae82c681cb035c13d81d704fa043c15f806d0532044c11640d7818e090405b806f01ae0ad41f783e3082a06ca06bc2b9050608b2063c0011d3a01ba05bc001016e09042c9834b00dd02de671800100de0fbc05b82b504f61eb40eb827d000208b403680d70532067439b86d3057e01c42a181a125d20f7c472911a816f17241f181b2815b37b421f40ab8fae03d2053c7e3166d017e3eb87e301ea03e4531404b80be00040258c0900a9017e02f80c717b60dc40d78b1b027e2cd45e48a6101be07745a7883f1082029c4198879062e110c5f38bd301b21d1c5bc84f105062e3418c8b6680bf0dc40d68371035e2c6c07a80f917ce160c3ce84cd0eaa486435d800114c216cc0638bdb02e225e459a80df015a16a45a787630ad222545b38831106a0c148a891991186)))) (q (q (ReplayFast.packedGroup 6 0x14410f824101ca064c0008067057201bc03087f5016e06cc1cb80c118420ed2033c061000201bc0078051043e09043f3829d016e1a5c14182b480c301841f7824080c3064c000860d00dd0166009917e80af38f49b8405387460082028c0510b2a064c0dc8697016d014603f81930366014400785910326121414b86a5037203042ae8463242a10bc35d82b506a6075a028c22d056a0a0c15c4047a422047a01bc1b503f20852007c04700921bac0ea806d0f5a16dc023921523ae027c00086b9001e064401b822d01de0bcc2a280d32095011e01b81b8807f132c704816904b900de0428026806706ac0d48173053a090401387d501e900960c08194804705e47c4401983363d82009c619030a006400280130c2a185c32d865d0bfe01bc27a802304124b0c0198109032a212c47b87af0dfe08e45308687192a1e2c33287fb0242024c07940238c2a185c32d84f500ee008c32d80248067001408781090d7a43bc0c58f6a8033006401b8209006608b201ec33d109100de32d806f0ba2197401f92c30026185c01b87890f1600f201fc65b0bc2004c32e876c8067196c53087e30c2a185c27a865b14c206643eb80231601006600986190c2e196c32e85ff097200640238033007e00ec7b387911eb900fe2e890d50f1643aa019c4b5087a12e4961803f0ba200f43c58032808f196c32e84b90c2e006400985e10412494402380510ba243aa028c0130cb6197425c80190412185c2f09251008e1e2c2e890d4808f0594869879121b900fe01d8527006e05942678f511d7a3da201bc037006500f67b6818b21e1007600e87e70f8500de01d81651efd00ce88d818b1f29009630a861709ea177a011c0130c32196c32e921914e646b4109829f035a07c200cc1e50cb6197425c80130c32185430b8213003200940118397243206b41d88a7303e20a7a011c65b0cba12e430a86170026186410985d11c4612e425a858700c6008c70483bb00a9009625c84f503ca084c12384b90ba206b40f88e22804749c48e684628033079412f80190046033c32e80130cb612e430a861709ea009453981bf053e46b437f8c950fce31d2012c25f019e079430c861504f21bfc6338cd319861f9c6584023819e004c30c82130cb6197425c86150c2e0a44146802504f20a7c8bb8425074209d44ee822916f208bc8d68d231a221cdc06a862b06ba06ac548401984be178432e81e50026186410992510cb612d421e84b90c2a185c00c865b004a0a3414880f700450096148822f08e606b404040238c2a185c27a80cf00261864109865b0cba09e414f9177235a0e846918d1104ea03544ee835d16f2243439b87852001006600c85d1222e019c861401980320594891401982ca133c85790f5057a0742009c6150c2e196c1088013007a014c00c80fb1f4601f42e887891f210066029803d0046004c10382110c32185430b865b0cba178474a91c92692014400c80590066097c01240338c2a014c0098207008e43a2012c65d0cb6185c30a86190422081c0098023007a014c74a934900a217848e4801900b2005c27680890bfe00fc0129141211e433c786863f0a1200d40f782f7046e07a417f9001056641e401b9340804b17fc32e86170c2a1864108802300a64d240288e950cb6081c009803d0bc2472400c8059007e00cc01283c31122226c37288010ea618cc01a863f2186036c0c781cf20e63fdc159818901fd009632e865b0c2e185430c8211040e004c011803d00a63a549a480510bc2472400c8059099200949e6908c804b135426485ff0cba185c30a86190422008c029934900a23a5432d8207002600f42f091c90032016401f8033004a0184861905f0c7e07240528035065a0bdc54c40258992211c3728057004a023c01a863f075a08fc7fb4061806617fc030403f9eae3d347d18f91007e18fc01a802510aa46448ee83c300c31ce40e740598112178c2ff803b1eae3d946d18f4d1f4600fc12f84cf0786224444d86e500ae200402c8025011e036c0e78fa1006a3c947a182b30cee038428a85170122161403740538026196c0e682110c32185c02980611eaa1e247ad40618dfe00f410382110c2e17fc0b68239108e212c37288f700a2175c34485db0ea61ebc7b34053807a03ec029403d8026008c108865b0cba018401e924b0c2a07340cb40618026008c92582110c2e196c0308f3500fa17443c48f3080c3004c011924b0422186430a86170cb6197401d803300fa17440cb904b2036069437f87af0472212c47b81270bad014e32d803d8dfe2982011c65b00de008c32e803d0076062c30c90ab0c2a084408e816d109623dc11c861700d6446a01ec2110c32185430b85ff007a3d447bf8f7b007e05b4427889900a63ddc26780510785014e00980478ba2004c32d865d097100f600982070422196c32e8165007a014c7b18023097100f64488847007a004c10886190c2a196c32e85e30bfe0144030803f04fe05b40e79319078608d47c882b31e4a132405281411a96011c13685410a8a162c01485c50e15018610881cd1ea9014e32e865b0c2e185430c821100a6018437281fd118a09645398f590422185432d8a731f4208e40b6884b11ee01ae02886ff01c5014e030812d1f4600fc03d81a4807b081c10886190c2a185c32d865d00d600f4029812d1efe) (q (ReplayFast.packedGroup 6 0x3d406d80d70196029406280e9024e03cc2a0809f0c7e099c00980e70d72028c0d040e781ae099c5ba40db81ae029403d804881af2e5c52c87e7179603ec1468b46816302c405b80da816302c400080d70361036e3ed8b96816300041d487bd0161032e05280b582360002057c0af0376062c81940af9e5e057c79640ad869214c2052c0a5000101660718164805312fc02c80288153012405786990d560632051c7390e6e353204ac085012a464a01bc3a90071007e00f80c5006e0ccc0bd80cf01a201e634e8000806f197c00f817b006e028c10a4037825a033c149803701b6406408b8256806f197c1498719025a142c01b8d01084d00de32f801f02f6041c1768763006e0002021c46f205100ee23584792055007e0bd80cf02aa0a4c06580db015a0334974822b07be1c240cd807901a2064430e8183020a033436880330086051408a801f007501e605a80cf02aa05ec056822b25d2033436a80cb01b600cc0bb80c50f4e250c3b980ff0e4e02042b68079085e02a205ac0cf02f602b497480cd0daa1b4406580db074605dc352837505c202d43938225007502b606580db018a05ec0678155025a000434e86a50d42034403c813301ce02b209cc7e71215039e073828d0729039e0738b508267292c52982811499006e3f3801a81ff033c0688d6b1ade4a1c3b98178818b000402480db025500ee0bb80cf0f4e10ec01d40a98172039c05487e7161902a605480c481cf1f9c5a040a98b0605c43ce8895051a20c45cb80a91731032e0958000817b076c1b0819c81471a940004095867a054a035c183012a1e2c3bf80130212465c0d6400f82b6003a034c7af14c5017606081a680b73cfc0c590648077023c2b6402981c6020c049803b00d6065c01480a500b612fc06980e500ba10dc21c844f08a201a407f83d900ce0434037406981c6065c03591c90c8e05a402d83410206416407281a926b60ef4065804a80bb15b43d2826900ce0d0407f91c88053016c3a084bf01c6034c0998335017a039404980a500d2016403592c3005200ec2b687ab030e09a405b820107b2028c8d88168807701740f0803b1dcd01766ce81df1b3100a621b843900ba0f64014400b81de04d400583930272088c20c86390026061c07391f91aaa019c93a8637041a0cbc70b832119ca049c8bc413986de03bc111824d041a18da048c0e501b60242092c04503b204e208eca63018b1f9c52940b180ce00e204bc13d033100260048c1c811b02c40af81b721e501b635c8108806b1f6c07a4031836200c40224025806a009401a806d02390226529810314c501be00080a50bbd018602485de806b00d4092806d006a050c0a640358002018401a863d05d2474c74a80e5035e0224048808d00dd02260dd823280df3e1c01d8e3880c301b40378089011e3a54072806d0366140c2b6863d00c218fc8e9800d05d24b0c062914b02fa049c033805103d6025a0bed1d30c7a01b474a8089011e03940d985030ada03140da863f037205f401c41b9a3a600d431e806d1d2a022404780e50366140c2b680c5036a0ba40dc801d0a2200e20dccf33037640fa091c05d01c61c5c0dc86b90db20d1c1a7812304ea01420dcc77903a6219c0f186e8818b01841e88716811b023404080c4806b00d40408000806b00040dc91d31d2a0394276863d05d24d2496180a5021e117c8a5807b0c7e08fc01a81bf036a06f20dfc1bb21c6422c83682f705fd06f601a8f331eca3d3417b81bd203205f412f8b56837b003400b804500ce01440f580c2837318f403041b5801a005c8498c09018506ce6d181bb1db106be0528060827b06dc0af9066827304e409e8d12835b09cc0dd828e82c70abc304816281bf1f9c06f41ab80f63a520d4c5eb0bc223ec10e91b0834306840db815f223d06660cc906a82bb05747ce41a1a26605fc888419982fe41920b2c0e501a601a207ec0fd0331046e040809101ca04ac08d86a10193012401c40978186032404b818e81fb068407e8164834b0394048416582ca442a0d0c1df033106760ed801304310166072806100b209120cdc61b232d065e25f819683330664884817f224d06660af81b72229003e8ca800e8223044400740d181a2003a0cbcdef001d0656125800e81330264007419390e6003a0c7d187001d02fe05f800e83131374007415782ae003a03cc079001d045e08b800e830b0d340074181868a003a0bec17d001d05ee186800e82f306f400741738b82003a0b6c55f001d05a62e5800e82ab173c0074153a5c6003a096c595001d04ae0a9800e824f1334007405b80b6003a090c2dd001d046e754800e81b30364007410f88ea003a083c4a3001d040e312800e81f7230400740f982aa003a079c0f9001d03a690c800e81cb16c400740e38a6e003a070c53d001d036e29d800e81a7161400740cf8b66003a060c5b5001d02de0d6800e814b12bc00740938956003a048c5d3001d023e2e6800e811b162c00740858b12003a040c587001d01fe00780010dd6177c3eb86a70d2a02fc07a407d87162e6a03dc1c3001d01de03b8f8d036e3e7a03bc1e1037644d2037c45f000101b62e8800e80d710a40bd4067835e003a030c0130cc101461bc8716801f003c11640278e320eac0c1400f80de1bac00782bf03aa021401383ee801f00040378061001e) (ReplayFast.packedGroup 6 0x1fa400181d91496020c0028525232e0064108820f01fe004401d815f0f1609da00cc03700021a84013865b0992195400b80cb011e004c2b1800d000a14948cb8003086e1c243f48083014607640528109156a0cc403540058006032c00080270caa005c0478013086e196c38487e9010602dc0518439001a02948b5815f000a02bc23781bb1ef9001600b80cb0a26000c00080270caa023c00984370cb61c243f48083016e1a84043801b0992015c108820f00ca0a8c0184003819600040138655002e023c00984370cb61c243f486a10072009c384800d000a084407f80030021001605b80cb0002009c32a8017011e004c21b865b0e121fa422986a50d42028c21c800d00361324052800500860654075832906a238f4262805b09aa0422002c0a5001a008c013818b1fc604045258237000a083410183510032098401a4013806e02940c786750025005e26480a50a8202d2006c4c9014a00342a08130801b0004013801b014a474c006845f00a639e401b80fb0caa0ba496180810cb6029408781050245003600d802723a6003400b865505d2494432d80a515da1a4435086a50fd2030c1f081f501e900d601a8aaa80631ae40b140278002009c01892510c860452018c0a50036009c088845f0d3a1a840c9866b0146132402b806f012e00c408a80b7031a07c402684710d7207640d0811b01890136198813506da0ec46088262806306c40238038804f006c26480a5009a0454051807703b200040e58541008a01d403e86a10062063401381350d7205042388ab5012240240ae812920ed009e0528c11004d020e00086a1024901de0528082809b00dc00d84c9014a020c0c1808f0a82140c049856b2586013482c9161274600340a581571cf2117c350869d07c2086c10b80310662383a026c037014a060c04184c90a82143c03b87c50efa013489840938306020c0498ed51da609aa049c09304d607846ca409383c2365a048c0a501cd0236052846480671f5c0194085810a03b2008c0a5002101fe052825080fb029416d4075814a1482030c0a50e2d014e040914a808b029438d403381462f22016c0a31825007601b801f2032034432d839d027e01ba00dc06700020ea401c8067025a000400e83a9006602ec07780a30036406401682b100ea019c099402d814a1ae43b78333206240ac0ec8ab4803b029403d801b814600041d480670036076408e401b80020ea4033803900e2019c01980a5025a05cc0779033003a028c0338033014a011409680ef2066006c01640519a361f3c68c403781ca012402880c1019e000401b81b080a3033c046404d8f7e03d2021cf2f1eea11e47c4403ba3f60012016c02d14f100d63e78aa8805b03741ac402181220002009c02d00990046051801121de00ec87f40118536010c87b40038022004c0109019009600043f180350ede177c0018c09013900d680c831f01e60e5c5c78323236a2dea008c0010042004c072810f0146406401a876f02d6029403d812d003e1e2c3bf8795063e1e3c0ec805100664ba448283a30a2200440238513017a185c06b4051803a03bc81e904509c6410a023c30325d100d605280e9013e0b6c000402181ea004c01080a500f61f3c01a8067008e0c7c05680b700023a745c78a63166e2f5458e83230b5e15f45bd813516d204bc5a881d30641011e18f80b707220ec41b7837314c62cdc5ea8b1d16a216bc18c857d025e2da201ac7cf00260084052807b006a0c7c5d080010d161a8416b8c190ede451c22f8051067e12a40f99325053d0086055804a8027004c02580ab009201840098021064a1fc45c6402180c21dbc02380210742232c029801307062e6c5cc8b5916fe026c3c740618092004c02380f900a9011e0308013809202543c58797012601fc3bf80130272007c0388b9b16fe02c4593807d02a2011a058c9431c5e007c03880a5019a294c337817303ee07648884013803e05cc03780cf0026034204ac093019201fe04a810301b203cc03f93070229025600080a50d161a8416b876f012a007c0b78120812b1c8405288c9260e1c42049c0a5063e024c042804900021a2c35082d7075230643b78095067e0cf407a83150f3e1f6c0fc8b0d17362dbc2d381591732452c08640938092024c00080390256007c2a04093809200043bf87950072033c00f87c5020e04ac36880710ede061440c8087224101fe33480b080df012403f80a500aa0004604806e811b18b4025407f800203f40c18093009601242a080d300c21f5c0ba88cb01ea023403f80be8127024c07b80330223055c05940f7814a01c4049878500c6044402481b101ee04b405d4111a06e06dc81940f787520322049c049014a03f42a0807108be024c350811700660ddc0f8813b022203da09dc0a5011b1dbc199808c81ef0294092804501ee40ca08bc0a508be1a743508193086e01240d88039025a0a9c01f40939fc606dc7f340718002045c03880a28123024c0484089874a1f8c3eb808914c603d435381c682372ad406a813a822f1c9474e86e0817f452c05f409181020242013c0270e3504560528718820b21f431f81a4801749c40058e7881ff02dc0f840e78e32458404b40db8c7a033c00f83a326920ba40d340d7830604b400f80a30996076412e801d018b40f40bf90328163186c0fb40a38162))) (q (ReplayFast.packedGroup 5 0x1c00785ad0fae1f8c07a80f320322e3c0088005107e210c5a88833100a0054001836f0902094c127854b0142074c3c040078042019c00d80210fae001c07480f4800f00043f187d70042007c0118c250016040c06c8373002604d47428bf927122ff400e8017000e0022011c7e3004203cc58e4021803617e41c4800118120dfc3eb87f101ea2d040b68166803f006c00f802100ce1fc45cb4021805a1fc43eb87e317fe305c03380f31829007e00d80c70bfa03cc01980f4802f038400b400585220012001c0030151007608980048037000c02540198006015200bc0370311005600181808027000c8de40119c3a0012007c0d50009003624b80048017000c07840058002000c00287f114c1001e00180e300b200a2002c00514a603d40248003006e298409387610111001608c80038002000c0bd80050d420124001801f007100160108003800a000403e800b026e029403d8007000603d43e78bd4801701240024007864e0016002804502160014009801b0362000c003806f014a01ec023800a800f001403c8044800b00dc00980cb011e149c00d81b1104a029432d8655000a01ec0388725000e003400780a30b4a00e497480cd04ba1b443aa81f7028e1aec3848149085e009408f88c7100a11ec0ec80690211003e00280cb104a003a006c00501962094006800f801e0002006c037014a001403d801b036200e48eb801d007d001e052800500f601c432a80130196006c0d8882503460004007800704120844006878501164dc403f814f1bd604943a080150ede43ba007c0990d420182003c65b0026029400d81b100724ba406686d103ee1c2401280b90f5e0422002c0370caa196c0c380130196023c00d81b1104a000c2a08047001600140cf8007001e07043d18920801f00dc042804f00c20c449124007806e1a8416b87150109001632a80030cb6006c0d880cb0a82011c005800f002602946e083330ede004438480850be6130c0008007038a0012009c0370196006c0d88003002619548ae80db05d2069c19e8017001630640004017802602940d54013806e032c00d81b1022a190c8b0807304ba069c1cf808c801b018c032805c8017037c0284005814a2b1c3f3802b15ed000e00b800d004e195432d801b09920294065808f0002004c2b184370146021c001845f00c2001400381b11d3a063400586e9015e04d408d806c800f00dc02386e9000e058440b400580020294001845f004e195400b80cb011e004c21c801b0422083c059804123da330c01e86230361000e01b8001004e195400b80cb011e004c05184370ac6003432d84c9014a1c2435086a508a6) (q (ReplayFast.packedGroup 1 0x400d8019181200ba001c00300be001e05b80050006006c07980a6800b02ac00d40038042006c3eb800301ea1aec0744003803e006c00680010092) (ReplayFast.packedGroup 0 0x18005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38282 : (runProg 6 (evenMask 217) (s38282,get4 s38282 0) p38282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h34 h60 h64 h72 h76 h80 h84 h98 h103
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s38282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,Z7028,(R u1 Z3 1)⟩,⟨(R u84 Z1018 84),(R Z4524 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u34 Z1832 34),Z5146,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2523 49),Z6142,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3589,Z7311,(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1203 24),(R Z4782 u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2001,Z5472,Z2001,Z2001⟩,⟨Z2753,Z6426,Z2753,Z2753⟩⟩,⟨⟨(R u24 Z365 24),Z3825,Z7709,(R u24 Z365 24)⟩,⟨Z1388,(R Z4903 u72 72),Z1388,Z1388⟩,⟨Z2214,(R Z5709 u103 103),Z2214,Z2214⟩,⟨(R u24 Z2856 24),Z6664,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4116 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,(R (R Z4992 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2338 45),Z5966,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u60 Z3060 60),Z6854,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,Z7092,(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R Z4592 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,Z5185,Z1864,Z1864⟩,⟨(R Z2574 u98 98),Z6202,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z247,Z3645,Z7499,Z247⟩,⟨(R u29 Z1255 29),(R (R Z4818 u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2050,Z5522,Z2050,Z2050⟩,⟨Z2774,Z6510,Z2774,Z2774⟩⟩,⟨⟨Z466,Z3882,Z7785,Z466⟩,⟨Z1414,(R (R Z4922 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2239,Z5746,Z2239,Z2239⟩,⟨(R u113 Z2921 113),Z6724,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4194,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1594 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2385 45),Z6010,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6874,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,Z7148,(R u65 Z62 65)⟩,⟨Z1120,Z4720,Z1120,Z1120⟩,⟨(R u34 Z1931 34),(R Z5260 u103 103),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2612 113),Z6270,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z293,Z3715,Z7546,Z293⟩,⟨Z1327,(R Z4845 u72 72),Z1327,Z1327⟩,⟨(R u109 Z2115 109),Z5550,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2796,Z6582,Z2796,Z2796⟩⟩,⟨⟨(R Z508 u76 76),(R Z4012 u72 72),Z7824,(R Z508 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5788,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2982,Z6757,Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4340 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5028 u12 12) u76 76),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u64 Z2452 64),Z6058,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3237,Z6926,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,Z7212,(R u1 Z104 1)⟩,⟨(R u24 Z1155 24),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1974,Z5422,Z1974,Z1974⟩,⟨(R Z2675 u124 124),Z6372,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z323,Z3767,Z7605,Z323⟩,⟨Z1355,(R (R Z4868 u72 72) u103 103),Z1355,Z1355⟩,⟨Z2178,Z5620,Z2178,Z2178⟩,⟨Z2835,Z6620,Z2835,Z2835⟩⟩,⟨⟨Z557,(R (R Z4062 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1505 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),Z5856,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3037,Z6810,Z3037,Z3037⟩⟩,⟨⟨Z927,Z4408,Z927,Z927⟩,⟨Z1815,(R (R Z5047 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2506 113),Z6092,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3274 64),Z6989,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3339,Z7050,(R u1 Z12 1)⟩,⟨(R u84 Z1025 84),Z4548,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1836,Z5160,Z1836,Z1836⟩,⟨(R u49 Z2527 49),Z6150,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3595,Z7324,(R u84 Z183 84)⟩,⟨(R u24 Z1210 24),(R Z4801 u72 72),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2032,(R Z5482 u103 103),Z2032,Z2032⟩,⟨Z2757,Z6434,Z2757,Z2757⟩⟩,⟨⟨(R Z375 u16 16),Z3854,Z7769,(R Z375 u16 16)⟩,⟨Z1394,(R (R Z4908 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2220,(R Z5717 u103 103),Z2220,Z2220⟩,⟨Z2867,Z6676,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z708 80),Z4132,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1566 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2358 109),Z5978,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6859,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,Z7119,(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R Z4636 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1868 u98 98),Z5213,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2578 49),Z6218,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z262,Z3672,Z7531,Z262⟩,⟨(R u93 Z1287 93),(R Z4824 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2056,Z5530,Z2056,Z2056⟩,⟨Z2778,Z6518,Z2778,Z2778⟩⟩,⟨⟨(R Z480 u12 12),(R (R (R Z3974 u12 12) u72 72) u76 76),Z7798,(R Z480 u12 12)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z4927 u12 12) u76 76),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u60 Z2245 60),(R Z5753 u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u113 Z2934 113),Z6732,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z806 80),Z4220,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u64 (R u24 Z1621 24) 64),(R (R Z5014 u12 12) u76 76),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨(R u45 Z2395 45),Z6018,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6885,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,Z7153,(R u65 Z67 65)⟩,⟨Z1139,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1139,Z1139⟩,⟨Z1940,Z5283,Z1940,Z1940⟩,⟨(R u113 Z2616 113),Z6278,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3733,Z7553,(R Z297 u72 72)⟩,⟨Z1333,(R Z4854 u72 72),Z1333,Z1333⟩,⟨Z2136,(R Z5564 u103 103),Z2136,Z2136⟩,⟨Z2809,Z6590,Z2809,Z2809⟩⟩,⟨⟨Z512,(R (R Z4020 u72 72) u103 103),Z7846,Z512⟩,⟨(R u93 Z1490 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z5797,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2992,Z6770,Z2992,Z2992⟩⟩,⟨⟨Z883,Z4364,Z883,Z883⟩,⟨Z1773,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1773,Z1773⟩,⟨(R u80 Z2470 80),Z6070,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3260 u128 128),Z6952,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3547,Z7265,(R u65 Z118 65)⟩,⟨Z1174,(R Z4754 u72 72),Z1174,Z1174⟩,⟨Z1982,Z5434,Z1982,Z1982⟩,⟨(R u113 Z2708 113),Z6384,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3793,Z7613,(R Z347 u72 72)⟩,⟨Z1359,(R Z4875 u72 72),Z1359,Z1359⟩,⟨(R Z2187 u98 98),Z5645,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2839 u103 103),Z6632,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4078 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1509 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),Z5868,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,Z6830,Z3043,Z3043⟩⟩,⟨⟨(R Z957 u20 20),Z4420,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u34 Z1820 34),(R (R Z5053 u12 12) u76 76),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2510 113),Z6108,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3278 64),Z7004,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,Z7066,(R u65 Z21 65)⟩,⟨(R u84 Z1035 84),Z4556,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1850,(R Z5167 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6160,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z218,Z3632,Z7390,Z218⟩,⟨(R u24 Z1217 24),(R (R Z4805 u72 72) u103 103),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2037,Z5495,Z2037,Z2037⟩,⟨Z2763,Z6442,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z434 65),Z3868,Z7773,(R u65 Z434 65)⟩,⟨Z1406,(R (R Z4912 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2224,(R Z5728 u103 103),Z2224,Z2224⟩,⟨(R Z2887 u128 128),Z6682,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z722,Z4156,Z722,Z722⟩,⟨(R u93 Z1580 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),Z5994,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u60 Z3068 60),Z6864,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,Z7125,(R u1 Z38 1)⟩,⟨(R u24 Z1096 24),Z4666,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z1873 45),Z5225,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2589 49),Z6244,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z269,Z3682,Z7535,Z269⟩,⟨Z1304,(R Z4829 u72 72),Z1304,Z1304⟩,⟨Z2073,Z5538,Z2073,Z2073⟩,⟨Z2782,Z6526,Z2782,Z2782⟩⟩,⟨⟨Z492,(R Z3992 u72 72),Z7804,Z492⟩,⟨(R u84 Z1450 84),(R (R Z4931 u12 12) u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u60 Z2254 60),(R Z5767 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z2949 60),Z6741,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4314,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5019 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2409 109),Z6030,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3183,Z6893,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,Z7159,(R u1 Z90 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z4739 u12 12) u72 72) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1954,(R Z5290 u103 103),Z1954,Z1954⟩,⟨(R Z2651 u20 20),Z6288,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z304,Z3739,Z7559,Z304⟩,⟨Z1344,(R Z4859 u72 72),Z1344,Z1344⟩,⟨(R u34 Z2151 34),Z5580,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2815,Z6602,Z2815,Z2815⟩⟩,⟨⟨Z531,(R Z4033 u72 72),Z531,Z531⟩,⟨(R u93 Z1494 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),(R Z5824 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2996 u124 124),Z6797,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z908,Z4381,Z908,Z908⟩,⟨(R Z1787 u33 33),(R (R Z5037 u12 12) u76 76),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u80 Z2479 80),Z6078,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u64 Z3266 64),Z6962,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,Z7272,(R u65 Z128 65)⟩,⟨Z1191,(R (R Z4760 u72 72) u103 103),Z1191,Z1191⟩,⟨Z1989,Z5449,Z1989,Z1989⟩,⟨(R u113 Z2720 113),Z6406,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3809,Z7698,(R (R Z351 u72 72) u103 103)⟩,⟨Z1370,(R (R Z4881 u72 72) u103 103),Z1370,Z1370⟩,⟨Z2197,Z5668,Z2197,Z2197⟩,⟨(R u64 Z2845 64),Z6644,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4088 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),Z5931,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3048 u124 124),Z6836,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z962,Z4464,Z962,Z962⟩,⟨Z1824,Z5092,Z1824,Z1824⟩,⟨(R u113 Z2514 113),Z6118,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7011,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3366,Z7087,(R u65 Z25 65)⟩,⟨(R u84 Z1039 84),Z4572,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1854,Z5173,Z1854,Z1854⟩,⟨(R u113 Z2552 113),Z6182,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,Z7493,(R u65 Z232 65)⟩,⟨(R u24 (R Z1224 u20 20) 24),(R Z4814 u72 72),(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2044,Z5508,Z2044,Z2044⟩,⟨Z2770,Z6502,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z447 65),Z3878,Z7778,(R u65 Z447 65)⟩,⟨Z1410,(R (R Z4916 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2235,Z5736,Z2235,Z2235⟩,⟨(R (R Z2891 u88 88) u128 128),Z6694,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4182,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2381,Z6002,Z2381,Z2381⟩,⟨(R u60 Z3072 60),Z6869,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3456,Z7143,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u24 Z1108 24),Z4706,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1906 109),Z5233,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),Z6262,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3691,Z7541,Z283⟩,⟨Z1316,(R Z4838 u72 72),Z1316,Z1316⟩,⟨(R (R Z2081 u72 72) u103 103),Z5544,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2786,Z6574,Z2786,Z2786⟩⟩,⟨⟨Z504,(R Z4006 u72 72),Z7809,Z504⟩,⟨(R u29 Z1477 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2270,Z5781,Z2270,Z2270⟩,⟨(R u60 Z2962 60),Z6750,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4332,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u34 Z1723 34),(R (R Z5023 u12 12) u76 76),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u109 Z2421 109),Z6046,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3208 u128 128),Z6908,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,Z7207,(R u1 Z100 1)⟩,⟨Z1148,(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),Z1148,Z1148⟩,⟨Z1970,Z5309,Z1970,Z1970⟩,⟨Z2666,Z6368,Z2666,Z2666⟩⟩,⟨⟨Z314,Z3759,Z7598,Z314⟩,⟨Z1348,(R Z4863 u72 72),Z1348,Z1348⟩,⟨Z2165,Z5606,Z2165,Z2165⟩,⟨Z2822,Z6612,Z2822,Z2822⟩⟩,⟨⟨Z550,(R Z4044 u72 72),Z550,Z550⟩,⟨(R u93 Z1498 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),(R Z5837 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3006 60),Z6802,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u84 Z923 84),Z4388,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1811,(R (R Z5042 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u49 Z2494 49),Z6082,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6983,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z7284,Z141⟩,⟨(R Z1197 u88 88),(R Z4773 u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1996,Z5464,Z1996,Z1996⟩,⟨Z2748,Z6418,Z2748,Z2748⟩⟩,⟨⟨Z357,Z3816,Z7703,Z357⟩,⟨Z1382,(R Z4890 u72 72),Z1382,Z1382⟩,⟨Z2209,(R Z5682 u103 103),Z2209,Z2209⟩,⟨(R u64 Z2851 64),Z6656,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4105 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z5954,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6850,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u84 Z971 84),Z4492,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1828,Z5126,Z1828,Z1828⟩,⟨(R u113 Z2518 113),Z6134,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3318,Z7022,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3333,Z7029,(R u1 Z4 1)⟩,⟨(R u84 Z1019 84),Z4534,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u34 Z1833 34),Z5147,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2524 49),Z6144,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3591,Z7312,(R (R Z166 u12 12) u20 20)⟩,⟨(R u24 Z1204 24),(R Z4783 u72 72),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2002,Z5474,Z2002,Z2002⟩,⟨Z2754,Z6428,Z2754,Z2754⟩⟩,⟨⟨Z366,Z3830,Z7710,Z366⟩,⟨Z1390,(R (R Z4904 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2217,Z5713,Z2217,Z2217⟩,⟨(R u64 (R u24 Z2858 24) 64),Z6666,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4118 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),Z5968,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u60 Z3061 60),Z6856,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,Z7093,(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),Z4608,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u98 98),Z5186,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2575,Z6210,Z2575,Z2575⟩⟩,⟨⟨Z249,Z3647,Z7513,Z249⟩,⟨(R u29 Z1261 29),(R Z4820 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2053,Z5526,Z2053,Z2053⟩,⟨Z2775,Z6512,Z2775,Z2775⟩⟩,⟨⟨Z469,Z3884,Z7788,Z469⟩,⟨(R u60 Z1417 60),(R (R Z4923 u12 12) u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2240,Z5748,Z2240,Z2240⟩,⟨(R u113 Z2927 113),Z6725,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z758 80),Z4196,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1595 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2386 45),Z6012,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6875,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,Z7149,(R u65 Z63 65)⟩,⟨Z1127,Z4730,Z1127,Z1127⟩,⟨(R u34 Z1935 34),Z5264,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u113 Z2613 113),Z6272,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3716,Z7547,(R Z294 u72 72)⟩,⟨Z1328,(R Z4848 u72 72),Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z5555,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2797,Z6584,Z2797,Z2797⟩⟩,⟨⟨(R Z509 u76 76),(R Z4013 u72 72),Z7825,(R Z509 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5792 u103 103),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2989,Z6759,Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4354,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R Z2457 u16 16),Z6060,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3254,Z6948,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,Z7245,(R u65 Z115 65)⟩,⟨(R u24 Z1156 24),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z1975 u98 98),Z5424,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2681,Z6374,Z2681,Z2681⟩⟩,⟨⟨Z325,Z3773,Z7607,Z325⟩,⟨Z1356,(R Z4869 u72 72),Z1356,Z1356⟩,⟨(R Z2183 u98 98),(R Z5627 u103 103),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2836 u103 103),Z6622,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4066 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),Z5859,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,Z6811,Z3038,Z3038⟩⟩,⟨⟨Z934,Z4414,Z934,Z934⟩,⟨(R Z1817 u103 103),(R (R Z5049 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2507 113),Z6094,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7001,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3351,Z7054,(R (R u1 Z18 1) u33 33)⟩,⟨(R u84 Z1029 84),Z4550,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1837,Z5161,Z1837,Z1837⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6154,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3596,Z7372,(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1211 24),(R Z4802 u72 72),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2033,(R Z5483 u103 103),Z2033,Z2033⟩,⟨Z2758,Z6436,Z2758,Z2758⟩⟩,⟨⟨Z406,Z3860,Z7770,Z406⟩,⟨Z1395,(R (R Z4909 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2221,Z5718,Z2221,Z2221⟩,⟨Z2869,Z6678,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z711 80),Z4134,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1567 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),Z5980,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6860,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z7120,Z35⟩,⟨(R u93 Z1083 93),(R Z4644 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1869,Z5216,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z6222,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z3675,Z7532,Z263⟩,⟨(R u93 Z1292 93),(R Z4825 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z5531,Z2067,Z2067⟩,⟨Z2779,Z6520,Z2779,Z2779⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z3976 u12 12) u72 72) u76 76),Z7799,(R Z481 u12 12)⟩,⟨Z1440,(R (R Z4928 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2247,Z5754,Z2247,Z2247⟩,⟨(R u113 Z2939 113),Z6737,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4224 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u64 (R u24 Z1624 24) 64),(R (R Z5015 u12 12) u76 76),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u45 Z2396 45),Z6020,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6887,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,Z7155,(R u65 Z69 65)⟩,⟨Z1140,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1140,Z1140⟩,⟨(R u34 Z1943 34),(R Z5286 u103 103),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2617 113),Z6280,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z298,Z3735,Z7554,Z298⟩,⟨Z1335,(R Z4855 u72 72),Z1335,Z1335⟩,⟨(R u34 Z2138 34),Z5567,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2810,Z6592,Z2810,Z2810⟩⟩,⟨⟨Z524,(R Z4024 u72 72),Z524,Z524⟩,⟨(R u93 Z1491 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),Z5807,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2993 u124 124),Z6771,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4366,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1774,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1774,Z1774⟩,⟨Z2472,Z6072,Z2472,Z2472⟩,⟨(R Z3261 u128 128),Z6953,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3550,Z7266,(R u65 Z125 65)⟩,⟨Z1186,(R Z4757 u72 72),Z1186,Z1186⟩,⟨Z1983,Z5436,Z1983,Z1983⟩,⟨(R u113 Z2713 113),Z6386,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3794,Z7615,(R (R Z348 u72 72) u103 103)⟩,⟨Z1360,(R (R Z4876 u72 72) u103 103),Z1360,Z1360⟩,⟨(R Z2188 u98 98),Z5646,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2840,Z6634,Z2840,Z2840⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4080 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1510 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2326 109),Z5879,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3044,Z6831,Z3044,Z3044⟩⟩,⟨⟨(R Z958 u20 20),Z4436,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u34 Z1821 34),(R (R Z5056 u12 12) u76 76),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2511 113),Z6113,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3279 64),Z7006,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,Z7082,(R u65 Z22 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4558 u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1851,(R Z5168 u103 103),Z1851,Z1851⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6162,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3633,Z7395,(R u65 Z221 65)⟩,⟨(R u24 Z1221 24),(R Z4806 u72 72),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2038,Z5502,Z2038,Z2038⟩,⟨Z2764,Z6444,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z440 65),Z3874,Z7774,(R u65 Z440 65)⟩,⟨Z1407,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1407,Z1407⟩,⟨Z2225,(R Z5730 u103 103),Z2225,Z2225⟩,⟨(R (R Z2888 u88 88) u128 128),Z6683,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z724,Z4164,Z724,Z724⟩,⟨(R u93 Z1581 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),Z5996,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6865,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3452,Z7137,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u24 Z1099 24),Z4668,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u45 Z1885 45),Z5229,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2590 49),Z6252,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z270,Z3684,Z7536,Z270⟩,⟨Z1307,(R (R Z4830 u72 72) u103 103),Z1307,Z1307⟩,⟨(R (R Z2078 u72 72) u103 103),Z5540,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2783,Z6528,Z2783,Z2783⟩⟩,⟨⟨Z495,(R Z3993 u72 72),Z7805,Z495⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4932 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 Z2256 60),Z5770,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2956,Z6743,Z2956,Z2956⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4316,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5020 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2411 109),Z6034,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3205 u128 128),Z6894,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z7163,(R u1 Z91 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z4740 u12 12) u72 72) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1960,Z5296,Z1960,Z1960⟩,⟨Z2660,Z6350,Z2660,Z2660⟩⟩,⟨⟨Z308,Z3741,Z7579,Z308⟩,⟨Z1345,(R (R Z4860 u72 72) u103 103),Z1345,Z1345⟩,⟨(R u34 Z2154 34),Z5582,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2817,Z6606,Z2817,Z2817⟩⟩,⟨⟨(R Z533 u12 12),(R Z4034 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1495 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),(R Z5827 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2998 u124 124),Z6798,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u84 Z920 84),Z4382,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1788 u33 33),(R (R Z5038 u12 12) u76 76),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2482 u128 128),Z6079,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u64 Z3267 64),Z6964,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,Z7273,(R u65 Z129 65)⟩,⟨Z1193,(R Z4761 u72 72),Z1193,Z1193⟩,⟨Z1990,Z5454,Z1990,Z1990⟩,⟨Z2731,Z6408,Z2731,Z2731⟩⟩,⟨⟨(R Z352 u103 103),Z3810,Z7699,(R Z352 u103 103)⟩,⟨Z1374,(R (R Z4882 u72 72) u103 103),Z1374,Z1374⟩,⟨Z2198,Z5670,Z2198,Z2198⟩,⟨(R u24 Z2847 24),Z6646,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z5935,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3049 u124 124),Z6837,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u84 Z967 84),Z4466,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1825,Z5093,Z1825,Z1825⟩,⟨(R u113 Z2515 113),Z6120,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7014,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,Z7088,(R u65 Z26 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4576,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1861,Z5179,Z1861,Z1861⟩,⟨(R u113 Z2553 113),Z6184,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,Z7494,(R u65 Z233 65)⟩,⟨(R u24 (R Z1226 u20 20) 24),(R Z4815 u72 72),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2045,Z5511,Z2045,Z2045⟩,⟨Z2771,Z6504,Z2771,Z2771⟩⟩,⟨⟨Z455,Z3879,Z7779,Z455⟩,⟨Z1411,(R (R Z4917 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2236,Z5737,Z2236,Z2236⟩,⟨(R (R Z2892 u88 88) u128 128),Z6696,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4184,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,Z6004,Z2382,Z2382⟩,⟨(R u60 Z3076 60),Z6870,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3458,Z7145,(R u1 Z43 1)⟩,⟨(R u24 Z1110 24),Z4714,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R Z1920 u103 103),Z5236,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2603 113),Z6264,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z3696,Z7542,Z290⟩,⟨Z1321,(R Z4839 u72 72),Z1321,Z1321⟩,⟨Z2083,Z5545,Z2083,Z2083⟩,⟨Z2787,Z6576,Z2787,Z2787⟩⟩,⟨⟨Z505,(R Z4008 u72 72),Z7810,Z505⟩,⟨(R u29 Z1483 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2273,Z5782,Z2273,Z2273⟩,⟨Z2965,Z6751,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4334,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R Z5024 u12 12) u76 76),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u109 Z2424 109),Z6048,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3209,Z6909,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,Z7208,(R u1 Z101 1)⟩,⟨(R u24 Z1149 24),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1971 u98 98),Z5312,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u84 Z2667 84),Z6369,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z315,Z3761,Z7599,Z315⟩,⟨Z1349,(R Z4864 u72 72),Z1349,Z1349⟩,⟨Z2166,Z5612,Z2166,Z2166⟩,⟨Z2828,Z6614,Z2828,Z2828⟩⟩,⟨⟨Z551,(R Z4046 u72 72),Z551,Z551⟩,⟨(R u93 Z1499 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z5845,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3009 60),Z6803,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4390 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1812 u103 103),(R (R Z5043 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2495 49),Z6084,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6984,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3578,Z7285,(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1198 u88 88),(R Z4774 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1998,(R Z5465 u103 103),Z1998,Z1998⟩,⟨Z2749,Z6420,Z2749,Z2749⟩⟩,⟨⟨(R u24 Z359 24),Z3818,Z7706,(R u24 Z359 24)⟩,⟨Z1383,(R Z4897 u72 72),Z1383,Z1383⟩,⟨Z2210,Z5693,Z2210,Z2210⟩,⟨Z2852,Z6658,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4106 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),Z5958,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u60 Z3056 60),Z6851,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u84 Z972 84),Z4500,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u34 Z1829 34),Z5133,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2519 113),Z6136,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3319,Z7023,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3335,Z7039,(R u1 Z5 1)⟩,⟨(R u84 Z1023 84),Z4538,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u34 Z1834 34),Z5148,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6146,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3593,Z7314,(R (R Z167 u12 12) u20 20)⟩,⟨(R u24 Z1205 24),(R Z4799 u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2030,Z5477,Z2030,Z2030⟩,⟨Z2755,Z6430,Z2755,Z2755⟩⟩,⟨⟨(R u24 Z369 24),Z3833,Z7715,(R u24 Z369 24)⟩,⟨Z1391,(R (R Z4906 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2218,Z5715,Z2218,Z2218⟩,⟨(R u24 Z2859 24),Z6668,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4120 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z5974,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u60 Z3062 60),Z6857,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3390,Z7099,(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),Z4616,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u98 98),Z5192,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2576 49),Z6212,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z255,Z3649,Z7514,Z255⟩,⟨(R u93 Z1281 93),(R Z4821 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2054,Z5527,Z2054,Z2054⟩,⟨Z2776,Z6514,Z2776,Z2776⟩⟩,⟨⟨Z477,Z3885,Z7789,Z477⟩,⟨(R u60 Z1420 60),(R (R Z4924 u12 12) u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2241,Z5749,Z2241,Z2241⟩,⟨(R u113 Z2928 113),Z6726,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z759 80),Z4200,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1606,(R (R Z5012 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2393 45),Z6014,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6876,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3465,Z7150,(R u65 Z64 65)⟩,⟨Z1128,Z4732,Z1128,Z1128⟩,⟨(R u34 Z1936 34),Z5275,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u113 Z2614 113),Z6274,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3719,Z7548,(R Z295 u72 72)⟩,⟨Z1329,(R Z4849 u72 72),Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R Z5561 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2803,Z6586,Z2803,Z2803⟩⟩,⟨⟨Z510,(R Z4014 u72 72),Z7835,Z510⟩,⟨(R u93 Z1488 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5794 u103 103),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z2990,Z6760,Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4356,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1765,Z1765⟩,⟨Z2466,Z6066,Z2466,Z2466⟩,⟨(R Z3258 u128 128),Z6950,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,Z7257,(R u65 Z116 65)⟩,⟨(R u24 Z1158 24),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1976 u98 98),Z5425,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u49 Z2682 49),Z6378,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z340,Z3774,Z7608,Z340⟩,⟨Z1357,(R Z4872 u72 72),Z1357,Z1357⟩,⟨(R Z2184 u98 98),Z5633,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2837 u103 103),Z6624,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4068 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),Z5864,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3041,Z6813,Z3041,Z3041⟩⟩,⟨⟨Z936,Z4416,Z936,Z936⟩,⟨Z1818,(R (R Z5050 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2508 113),Z6102,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7002,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z7059,(R u65 Z19 65)⟩,⟨(R u84 Z1030 84),Z4552,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1838,Z5163,Z1838,Z1838⟩,⟨(R u49 Z2529 49),Z6156,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3613,Z7378,Z194⟩,⟨(R u24 Z1215 24),(R Z4803 u72 72),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2034,Z5492,Z2034,Z2034⟩,⟨Z2760,Z6438,Z2760,Z2760⟩⟩,⟨⟨(R u1 Z408 1),Z3861,Z7771,(R u1 Z408 1)⟩,⟨Z1396,(R (R Z4910 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2222,Z5723,Z2222,Z2222⟩,⟨Z2872,Z6680,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z712 80),Z4136,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1568 29),(R (R Z4998 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),Z5986,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u60 Z3066 60),Z6861,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3422,Z7121,(R u1 Z36 1)⟩,⟨Z1091,(R Z4648 u103 103),Z1091,Z1091⟩,⟨(R Z1870 u98 98),Z5217,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2587 49),Z6226,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z267,Z3679,Z7533,Z267⟩,⟨(R u93 Z1293 93),(R Z4827 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2068,Z5532,Z2068,Z2068⟩,⟨Z2780,Z6522,Z2780,Z2780⟩⟩,⟨⟨(R Z483 u12 12),(R Z3980 u72 72),Z7800,(R Z483 u12 12)⟩,⟨(R u84 Z1441 84),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2248 60),Z5757,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2942,Z6739,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z813 80),Z4240,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1638 80),(R (R Z5016 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2397 45),Z6022,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3158,Z6890,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z7156,Z88⟩,⟨(R Z1142 u88 88),(R (R (R Z4737 u12 12) u72 72) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1948,(R Z5287 u103 103),Z1948,Z1948⟩,⟨Z2626,Z6282,Z2626,Z2626⟩⟩,⟨⟨(R Z299 u72 72),Z3737,Z7555,(R Z299 u72 72)⟩,⟨Z1336,(R Z4857 u72 72),Z1336,Z1336⟩,⟨(R u34 Z2145 34),Z5572,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2811,Z6594,Z2811,Z2811⟩⟩,⟨⟨Z525,(R Z4026 u72 72),Z525,Z525⟩,⟨(R u93 Z1492 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2302 45),(R Z5821 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2994 u124 124),Z6774,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4368,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1782,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1782,Z1782⟩,⟨(R u80 Z2474 80),Z6074,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3263,Z6954,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,Z7267,(R u65 Z126 65)⟩,⟨Z1187,(R Z4758 u72 72),Z1187,Z1187⟩,⟨Z1984,Z5438,Z1984,Z1984⟩,⟨(R u113 Z2714 113),Z6390,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3799,Z7625,(R (R Z349 u72 72) u103 103)⟩,⟨Z1368,(R (R Z4877 u72 72) u103 103),Z1368,Z1368⟩,⟨Z2189,Z5652,Z2189,Z2189⟩,⟨(R u64 Z2842 64),Z6638,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z564,(R (R Z4082 u12 12) u76 76),Z564,Z564⟩,⟨(R u93 Z1527 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),Z5883,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3046 u124 124),Z6832,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4442,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u34 Z1822 34),Z5058,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2512 113),Z6114,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3280 64),Z7009,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z7084,(R u65 Z23 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4560 u103 103),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1852,(R Z5170 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z6164,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,Z7490,(R u65 Z226 65)⟩,⟨(R u24 (R Z1222 u20 20) 24),(R Z4809 u72 72),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2039,Z5504,Z2039,Z2039⟩,⟨Z2768,Z6498,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),Z3875,Z7776,(R u65 Z441 65)⟩,⟨Z1408,(R (R Z4914 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2229,(R Z5731 u103 103),Z2229,Z2229⟩,⟨(R Z2889 u88 88),Z6690,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z745 u16 16),Z4174,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),Z5998,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6866,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3454,Z7138,(R u1 Z40 1)⟩,⟨(R u24 Z1106 24),Z4702,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u45 Z1886 45),Z5230,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2591 49),Z6258,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,Z3689,Z7539,Z281⟩,⟨Z1309,(R Z4831 u72 72),Z1309,Z1309⟩,⟨(R (R Z2079 u72 72) u103 103),Z5542,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2784,Z6570,Z2784,Z2784⟩⟩,⟨⟨Z502,(R Z3994 u72 72),Z7806,Z502⟩,⟨(R u29 Z1472 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2259 60),Z5772,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z2958 60),Z6745,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4326,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),Z6036,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3206 u128 128),Z6895,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z7165,(R u1 Z92 1)⟩,⟨Z1146,(R (R (R Z4741 u12 12) u72 72) u76 76),Z1146,Z1146⟩,⟨Z1965,Z5299,Z1965,Z1965⟩,⟨(R u84 Z2661 84),Z6358,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z309,Z3756,Z7581,Z309⟩,⟨Z1346,(R Z4861 u72 72),Z1346,Z1346⟩,⟨(R u34 Z2156 34),Z5593,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2818,Z6608,Z2818,Z2818⟩⟩,⟨⟨(R Z534 u12 12),(R Z4036 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1496 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R Z5828 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,Z6799,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z921 84),Z4384,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1789 u33 33),(R (R Z5040 u12 12) u76 76),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2490 49),Z6080,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3268 64),Z6965,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,Z7275,(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),(R Z4764 u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1994,Z5460,Z1994,Z1994⟩,⟨Z2734,Z6414,Z2734,Z2734⟩⟩,⟨⟨Z354,Z3811,Z7700,Z354⟩,⟨Z1377,(R Z4885 u72 72),Z1377,Z1377⟩,⟨Z2199,Z5671,Z2199,Z2199⟩,⟨(R u64 (R u24 Z2849 24) 64),Z6648,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4094 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z5939,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3050 u124 124),Z6848,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u84 Z968 84),Z4472,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1826,(R Z5094 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2516 113),Z6126,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 Z3284 64),Z7016,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,Z7089,(R u65 Z27 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4584,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1862,Z5182,Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z6198,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3642,Z7495,(R u65 Z239 65)⟩,⟨(R u24 (R Z1227 u20 20) 24),(R Z4816 u72 72),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2046,Z5516,Z2046,Z2046⟩,⟨Z2772,Z6506,Z2772,Z2772⟩⟩,⟨⟨Z459,Z3880,Z7780,Z459⟩,⟨Z1412,(R (R Z4919 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2237,Z5743,Z2237,Z2237⟩,⟨Z2893,Z6713,Z2893,Z2893⟩⟩,⟨⟨Z750,Z4186,Z750,Z750⟩,⟨(R u93 Z1592 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2383 45),Z6006,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6871,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3460,Z7146,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u24 Z1111 24),Z4716,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1924,Z5240,Z1924,Z1924⟩,⟨(R u113 Z2604 113),Z6266,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z291,Z3707,Z7543,Z291⟩,⟨Z1322,(R Z4840 u72 72),Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z5546,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2792,Z6578,Z2792,Z2792⟩⟩,⟨⟨(R Z506 u76 76),(R Z4009 u72 72),Z7813,(R Z506 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2279,Z5784,Z2279,Z2279⟩,⟨Z2978,Z6755,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4336,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z5025 u12 12) u76 76),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨Z2435,Z6050,Z2435,Z2435⟩,⟨Z3211,Z6911,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,Z7209,(R u1 Z102 1)⟩,⟨(R u24 Z1153 24),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R Z1972 u98 98),Z5420,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u84 Z2670 84),Z6370,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z320,Z3763,Z7602,Z320⟩,⟨Z1353,(R Z4866 u72 72),Z1353,Z1353⟩,⟨Z2174,Z5615,Z2174,Z2174⟩,⟨Z2831,Z6616,Z2831,Z2831⟩⟩,⟨⟨Z555,(R Z4048 u72 72),Z555,Z555⟩,⟨Z1500,(R (R Z4970 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z5852,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3015,Z6807,Z3015,Z3015⟩⟩,⟨⟨(R u84 Z925 84),(R Z4392 u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1813 u103 103),(R (R Z5045 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2498 49),Z6086,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3272 64),Z6986,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3585,Z7307,(R Z163 u12 12)⟩,⟨(R Z1199 u88 88),(R Z4775 u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1999,Z5466,Z1999,Z1999⟩,⟨Z2750,Z6422,Z2750,Z2750⟩⟩,⟨⟨Z360,Z3821,Z7707,Z360⟩,⟨Z1384,(R Z4899 u72 72),Z1384,Z1384⟩,⟨Z2212,Z5694,Z2212,Z2212⟩,⟨(R u24 Z2853 24),Z6660,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z671,(R (R Z4108 u12 12) u76 76),Z671,Z671⟩,⟨(R u93 Z1535 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),Z5960,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6852,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z988,Z4512,Z988,Z988⟩,⟨(R u34 Z1830 34),Z5137,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2521 113),Z6138,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3320,Z7024,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3337,Z7045,(R u1 Z9 1)⟩,⟨(R u84 Z1024 84),Z4540,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1835,Z5150,Z1835,Z1835⟩,⟨(R u49 Z2526 49),Z6148,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3594,Z7323,(R u84 Z177 84)⟩,⟨(R u24 Z1209 24),(R Z4800 u72 72),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2031,Z5479,Z2031,Z2031⟩,⟨Z2756,Z6432,Z2756,Z2756⟩⟩,⟨⟨(R u24 Z372 24),Z3837,Z7725,(R u24 Z372 24)⟩,⟨Z1393,(R (R Z4907 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2219,Z5716,Z2219,Z2219⟩,⟨(R u64 (R u24 Z2860 24) 64),Z6674,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨Z696,Z4130,Z696,Z696⟩,⟨(R u29 Z1565 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z5976,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6858,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3395,Z7100,(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),Z4620,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1867 u98 98),Z5212,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2577 49),Z6214,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z261,Z3651,Z7520,Z261⟩,⟨(R u93 Z1286 93),(R Z4822 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2055,Z5528,Z2055,Z2055⟩,⟨Z2777,Z6516,Z2777,Z2777⟩⟩,⟨⟨Z478,Z3966,Z7797,Z478⟩,⟨(R u60 Z1426 60),(R (R Z4926 u12 12) u76 76),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2242,Z5752,Z2242,Z2242⟩,⟨(R u113 Z2933 113),Z6729,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z776,Z4216,Z776,Z776⟩,⟨(R u64 (R u24 Z1615 24) 64),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u64 (R u24 Z1615 24) 64),(R u64 (R u24 Z1615 24) 64)⟩,⟨(R u45 Z2394 45),Z6016,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6878,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,Z7152,(R u65 Z66 65)⟩,⟨Z1131,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1131,Z1131⟩,⟨(R u34 Z1937 34),(R Z5277 u103 103),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2615 113),Z6276,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3721,Z7550,(R Z296 u72 72)⟩,⟨Z1330,(R Z4852 u72 72),Z1330,Z1330⟩,⟨(R u109 Z2128 109),(R Z5562 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2807,Z6588,Z2807,Z2807⟩⟩,⟨⟨(R Z511 u76 76),(R Z4016 u72 72),Z7844,(R Z511 u76 76)⟩,⟨(R u93 Z1489 93),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),(R Z5795 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2991,Z6766,Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4362,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1770,Z1770⟩,⟨(R u80 Z2468 80),Z6068,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3259 u128 128),Z6951,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,Z7259,(R u65 Z117 65)⟩,⟨Z1167,(R Z4753 u72 72),Z1167,Z1167⟩,⟨Z1978,Z5427,Z1978,Z1978⟩,⟨Z2705,Z6382,Z2705,Z2705⟩⟩,⟨⟨Z343,Z3792,Z7610,Z343⟩,⟨Z1358,(R Z4874 u72 72),Z1358,Z1358⟩,⟨(R Z2186 u98 98),Z5643,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2838 u103 103),Z6630,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4070 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1508 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),Z5865,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,Z6815,Z3042,Z3042⟩⟩,⟨⟨Z953,Z4418,Z953,Z953⟩,⟨(R u34 Z1819 34),(R (R Z5052 u12 12) u76 76),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2509 113),Z6106,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7003,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7060,(R u65 Z20 65)⟩,⟨(R u84 Z1031 84),Z4553,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1849,Z5164,Z1849,Z1849⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6158,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,Z7389,(R u1 Z195 1)⟩,⟨(R u24 Z1216 24),(R Z4804 u72 72),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2036,Z5494,Z2036,Z2036⟩,⟨Z2762,Z6440,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z415 1),Z3866,Z7772,(R u1 Z415 1)⟩,⟨Z1402,(R (R Z4911 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2223,Z5724,Z2223,Z2223⟩,⟨Z2878,Z6681,Z2878,Z2878⟩⟩,⟨⟨Z715,Z4148,Z715,Z715⟩,⟨(R u29 Z1569 29),(R (R Z5000 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2361 109),Z5988,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u60 Z3067 60),Z6863,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,Z7124,(R u1 Z37 1)⟩,⟨Z1095,Z4660,Z1095,Z1095⟩,⟨Z1871,Z5224,Z1871,Z1871⟩,⟨(R u49 Z2588 49),Z6242,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z268,Z3680,Z7534,Z268⟩,⟨(R u93 Z1299 93),(R Z4828 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2070,(R Z5534 u103 103),Z2070,Z2070⟩,⟨Z2781,Z6524,Z2781,Z2781⟩⟩,⟨⟨Z491,(R Z3990 u72 72),Z7803,Z491⟩,⟨(R u84 Z1444 84),(R (R Z4930 u12 12) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2250 60),(R Z5762 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2946,Z6740,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z819 80),Z4248,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1644 80),(R (R Z5017 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2398 45),Z6024,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3169 64),Z6892,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z7158,(R u1 Z89 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z4738 u12 12) u72 72) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1953,(R Z5288 u103 103),Z1953,Z1953⟩,⟨Z2628,Z6284,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3738,Z7558,Z300⟩,⟨Z1343,(R Z4858 u72 72),Z1343,Z1343⟩,⟨(R u34 Z2150 34),Z5573,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2812,Z6596,Z2812,Z2812⟩⟩,⟨⟨Z528,(R Z4030 u72 72),Z528,Z528⟩,⟨(R u93 Z1493 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),(R Z5823 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2995 u124 124),Z6793,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4380,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1783,(R (R Z5036 u12 12) u76 76),Z1783,Z1783⟩,⟨(R u80 Z2476 80),Z6077,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z6956,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,Z7268,(R u65 Z127 65)⟩,⟨Z1190,(R Z4759 u72 72),Z1190,Z1190⟩,⟨Z1987,Z5445,Z1987,Z1987⟩,⟨(R u113 Z2719 113),Z6394,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3800,Z7697,(R (R Z350 u72 72) u103 103)⟩,⟨Z1369,(R (R Z4879 u72 72) u103 103),Z1369,Z1369⟩,⟨Z2191,Z5666,Z2191,Z2191⟩,⟨(R u24 Z2844 24),Z6642,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z618,(R (R Z4084 u12 12) u76 76),Z618,Z618⟩,⟨(R u93 Z1528 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z5899,Z2329,Z2329⟩,⟨(R Z3047 u124 124),Z6835,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4462,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1823,Z5064,Z1823,Z1823⟩,⟨(R u113 Z2513 113),Z6115,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7010,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3365,Z7086,(R u65 Z24 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4568,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1853,(R Z5171 u103 103),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6178,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,Z7492,(R u65 Z227 65)⟩,⟨(R u24 (R Z1223 u20 20) 24),(R Z4811 u72 72),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2040,Z5505,Z2040,Z2040⟩,⟨Z2769,Z6500,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),Z3877,Z7777,(R u65 Z446 65)⟩,⟨Z1409,(R (R Z4915 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2232,Z5734,Z2232,Z2232⟩,⟨(R (R Z2890 u88 88) u128 128),Z6692,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4176,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1583 93),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2365 109),Z6000,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6867,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3455,Z7139,(R u1 Z41 1)⟩,⟨(R u24 Z1107 24),Z4704,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1905 109),Z5231,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2600,Z6260,Z2600,Z2600⟩⟩,⟨⟨Z282,Z3690,Z7540,Z282⟩,⟨Z1315,(R Z4836 u72 72),Z1315,Z1315⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5543 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2785,Z6572,Z2785,Z2785⟩⟩,⟨⟨Z503,(R Z3996 u72 72),Z7808,Z503⟩,⟨(R u29 Z1473 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2269,Z5777,Z2269,Z2269⟩,⟨(R u60 Z2959 60),Z6746,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4329,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5022 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2420 109),Z6038,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3207 u128 128),Z6896,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,Z7206,(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),(R (R (R Z4742 u12 12) u72 72) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1966,Z5308,Z1966,Z1966⟩,⟨(R u84 Z2664 84),Z6366,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z310,Z3758,Z7597,Z310⟩,⟨Z1347,(R Z4862 u72 72),Z1347,Z1347⟩,⟨Z2159,Z5601,Z2159,Z2159⟩,⟨Z2820,Z6610,Z2820,Z2820⟩⟩,⟨⟨(R Z536 u12 12),(R Z4042 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1497 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R Z5831 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3005 60),Z6801,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u84 Z922 84),Z4386,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1791 u33 33),(R (R Z5041 u12 12) u76 76),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2491 49),Z6081,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6966,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨Z139,Z3574,Z7280,Z139⟩,⟨(R Z1196 u88 88),(R Z4766 u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1995,Z5463,Z1995,Z1995⟩,⟨Z2744,Z6416,Z2744,Z2744⟩⟩,⟨⟨(R u24 Z356 24),Z3813,Z7701,(R u24 Z356 24)⟩,⟨Z1380,(R Z4887 u72 72),Z1380,Z1380⟩,⟨Z2204,Z5675,Z2204,Z2204⟩,⟨(R u24 Z2850 24),Z6654,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4104 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z5943,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3051,Z6849,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z969 84),Z4476,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1827,Z5110,Z1827,Z1827⟩,⟨(R u113 Z2517 113),Z6128,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,Z7017,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3382,Z7091,(R u65 Z28 65)⟩,⟨Z1042,Z4588,Z1042,Z1042⟩,⟨Z1863,Z5183,Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6200,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3644,Z7498,Z244⟩,⟨Z1254,(R Z4817 u72 72),Z1254,Z1254⟩,⟨Z2049,Z5521,Z2049,Z2049⟩,⟨Z2773,Z6508,Z2773,Z2773⟩⟩,⟨⟨Z465,Z3881,Z7784,Z465⟩,⟨Z1413,(R (R Z4920 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2238,Z5745,Z2238,Z2238⟩,⟨Z2916,Z6723,Z2916,Z2916⟩⟩,⟨⟨(R u80 Z755 80),Z4188,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1593 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2384 45),Z6008,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6872,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3462,Z7147,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1114,Z4718,Z1114,Z1114⟩,⟨(R u34 Z1925 34),Z5245,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2605 113),Z6268,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z292,Z3710,Z7544,Z292⟩,⟨Z1323,(R (R Z4841 u72 72) u103 103),Z1323,Z1323⟩,⟨(R u109 Z2110 109),Z5547,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2795,Z6580,Z2795,Z2795⟩⟩,⟨⟨(R Z507 u76 76),(R Z4010 u72 72),Z7818,(R Z507 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5785,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2979,Z6756,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4338 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5027 u12 12) u76 76),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u64 Z2449 64),Z6052,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3216 64),Z6912,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3528,Z7210,(R u1 Z103 1)⟩,⟨(R u24 Z1154 24),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1973 u98 98),Z5421,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u84 Z2673 84),Z6371,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z321,Z3765,Z7603,Z321⟩,⟨Z1354,(R Z4867 u72 72),Z1354,Z1354⟩,⟨Z2175,(R Z5617 u103 103),Z2175,Z2175⟩,⟨(R Z2834 u103 103),Z6618,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z556,(R (R Z4050 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1501 29),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z5853,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3018,Z6809,Z3018,Z3018⟩⟩,⟨⟨Z926,Z4406,Z926,Z926⟩,⟨(R Z1814 u103 103),(R (R Z5046 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6090,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨(R u64 Z3273 64),Z6987,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3586,Z7309,(R Z164 u20 20)⟩,⟨Z1200,(R Z4780 u72 72),Z1200,Z1200⟩,⟨Z2000,Z5471,Z2000,Z2000⟩,⟨Z2751,Z6424,Z2751,Z2751⟩⟩,⟨⟨(R u24 Z363 24),Z3823,Z7708,(R u24 Z363 24)⟩,⟨Z1385,(R Z4900 u72 72),Z1385,Z1385⟩,⟨Z2213,Z5701,Z2213,Z2213⟩,⟨(R u64 (R u24 Z2855 24) 64),Z6662,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4114 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),Z5962,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6853,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u84 Z1017 84),Z4516,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u34 Z1831 34),(R Z5140 u103 103),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2522,Z6140,Z2522,Z2522⟩,⟨Z3325,Z7027,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38282 ok38282)
