import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s23484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12886237248) (lf 57349) (lf 57349)) (node (lf 130303739076749) (lf 123157516910646) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078755400) (lf 85221681266702) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584194641) (lf 8781695104366632828964) (lf 7584194641) (lf 7584194641))) (node (node (lf 13490266249) (lf 1144021518340046878) (lf 13490266249) (lf 13490266249)) (node (lf 134702591025317) (lf 9371864809538799108124) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159866671304) (lf 127553751547952) (lf 123159866671304) (lf 123159866671304)) (node (lf 7852597337) (lf 135255768875116) (lf 7852597337) (lf 7852597337))) (node (node (lf 118209782145159) (lf 1080973874818842696) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 783720898397323308) (lf 1564843) (lf 1564843)) (node (lf 123709958095064) (lf 78074452492296) (lf 123709958095064) (lf 123709958095064)) (lf 3244301)) (node (node (lf 96218610196615) (lf 100066161770526) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 9372081002112122585152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 8781478919489890746382) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408207))) (node (node (node (lf 7158066364012550996100) (lf 15033172003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 123158724870216) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771155) (lf 16845553686) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662515) (lf 129753513033766) (lf 16443662515) (lf 16443662515))) (node (node (lf 11610988677) (lf 1135014320024813612) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407855654) (lf 8265006123018195828766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826971) (lf 1269840) (lf 1826971) (lf 1826971)) (lf 139104664527037)) (node (node (lf 10478164998020038606868) (lf 131948912164931) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107765) (lf 819750794927980590) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 9076545756577952743432) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 31339370061863) (lf 116559507521576) (lf 31339370061863) (lf 31339370061863)) (node (lf 57730333745161) (lf 9298240000213807661152) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016382146554406048989228) (lf 6789140491931134230550) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391835))) (node (node (node (lf 1006706695) (lf 783715955829489692) (lf 1006706695) (lf 1006706695)) (node (lf 62125695672361) (lf 17046683726) (lf 62125695672361) (lf 62125695672361)) (node (lf 103366625961301253300994070) (lf 1044925280483049499) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513980628) (lf 130849266335792) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 783713206178758790) (lf 98961281540148) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076626847213796245654) (lf 7527055300772736909352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 138001997496390) (lf 6241755165) (lf 6241755165)) (lf 1040509)) (node (node (lf 1843357) (lf 1080987068958376032) (lf 1843357) (lf 1843357)) (node (lf 4228309039) (lf 7084369478396991160372) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 135249057988616) (lf 16443547813) (lf 16443547813)) (lf 3457327)) (node (node (lf 101716168335525) (lf 131952938975276) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285802504266) (lf 1130522262853320712) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9298240007368016167084) (lf 747687701318516772) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3244399))) (node (node (node (lf 13355835527) (lf 1134992876326379548) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579221) (lf 7084261378811794538524) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 1130534359494672422) (lf 1777753) (lf 1777753)) (node (lf 140204310192311) (lf 130855172161606) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136283283) (lf 963875879145463872) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288703145) (lf 9371810772940340330536) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523604055) (lf 134150821412944) (lf 8523604055) (lf 8523604055)) (lf 3187075)) (node (node (lf 125905692598437) (lf 98966515908636) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806208975238779568176) (lf 8855337980866691924032) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911047) (lf 6789077437138304417806) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 3154485291) (lf 105565196386356) (lf 3154485291) (lf 3154485291)) (node (lf 61028197523471) (lf 16845471756) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317913796782) (lf 11006509092) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 13422362691) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674252) (lf 109964048269376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839151123) (lf 1071941932995690510) (lf 5839151123) (lf 5839151123)) (node (lf 7584161841) (lf 11140464678) (lf 7584161841) (lf 7584161841))) (node (node (lf 11476770955) (lf 918841537642201128) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 6420223629252828135454) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007709) (lf 135250333057072) (lf 1007709) (lf 1007709)) (node (lf 729145) (lf 1062977062656868432) (lf 729145) (lf 729145))) (node (node (lf 963870385950048390) (lf 112163272900684) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466523) (lf 9371756731943835041836) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 6789140484234552836104) (lf 843811) (lf 843811)) (lf 3326223)) (node (node (lf 127005875364007) (lf 116558836432926) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 1144024264971239496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 6125057704176870785044) (lf 16040960235) (lf 16040960235)) (lf 3244369))) (node (node (node (lf 2483101701) (lf 16107462768) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 13690847308) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269854716114) (lf 1044920335768289302) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2007157) (lf 12348489776) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835717) (lf 864786790463569966) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957927) (lf 8855392005370522796062) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 15570526312) (lf 2056395) (lf 2056395)) (lf 1139548160517701820)) (node (node (lf 12684861589) (lf 139646433083459) (lf 12684861589) (lf 12684861589)) (node (lf 12953559221) (lf 7896071250339426730030) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 972852292208689160) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 57728185999399) (lf 138549740404776) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 127553751703656) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639757) (lf 747680004737122326) (lf 139104127639757) (lf 139104127639757)) (lf 3318163))) (node (node (node (lf 1543626759) (lf 864776894858919964) (lf 1543626759) (lf 1543626759)) (node (lf 11216124835161333678124) (lf 138552693194836) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511432038389123694614) (lf 1107975678689460260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041811574325428) (lf 12348686392) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1155209) (lf 864791188510081078) (lf 1155209) (lf 1155209)) (node (lf 35737953558581) (lf 9371729708147047514152) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 1130531063107223622) (lf 16980386013) (lf 16980386013)) (lf 1040497)) (node (node (lf 319523) (lf 1144037459110920259) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 8855301945472603127860) (lf 8523341855) (lf 8523341855)) (node (lf 7047274567) (lf 6789140486433576091660) (lf 7047274567) (lf 7047274567)) (lf 3244337)) (node (node (lf 128105521160359) (lf 100067235512366) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871693) (lf 1130534357481406472) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574799) (lf 7969741127546529169444) (lf 69826572574799) (lf 69826572574799)) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 819744752982736926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638464533) (lf 8264898035527627112476) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401673) (lf 1130538757541249062) (lf 5973401673) (lf 5973401673)) (node (lf 1112522164304265398) (lf 15570108496) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 810733704834072708) (lf 1080969474624847936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897448) (lf 7896107275837910876200) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101321431) (lf 1130533263338471512) (lf 15101321431) (lf 15101321431)) (lf 3326211)) (node (node (lf 6641602578041397330052) (lf 112160655638556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 1080969471202017344) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 90169483231246) (lf 15503777959) (lf 15503777959)) (lf 3375425)) (node (node (lf 11745452171) (lf 116560312827956) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644899552838074382) (lf 1107970729880502284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974385) (lf 130852890460196) (lf 1974385) (lf 1974385)) (lf 10603749406)))) (node (node (node (node (lf 1204359) (lf 1335374) (lf 1204359) (lf 1204359)) (node (lf 26941189349391) (lf 117660629778496) (lf 26941189349391) (lf 26941189349391)) (node (lf 16309215443) (lf 16845537300) (lf 16309215443) (lf 16309215443)) (node (lf 132507124990184) (lf 1107976775717486630) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7453250302387237781643) (lf 783720904101576748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424645268) (lf 7379481342685233922078) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827037) (lf 101165472284728) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 1108016358136594512) (lf 1040507) (lf 1040507))) (node (node (lf 253979) (lf 1080976068271767619) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 8855301941074556616748) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 8560027915313891016712) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 8486285992611741450374) (lf 138549069316126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 9371954907919625748556) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 101165002326036) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 16912449603) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260750) (lf 131955086458956) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 1107970730551590934) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 1107986671322202160) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961593097067773902854) (lf 107214061289518) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 135802102669479) (lf 7379472340983537303592) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 15973179502) (lf 6510321749) (lf 6510321749)) (lf 115457101795695841518534718)) (node (node (lf 10551960982613777399822) (lf 1080980466318344259) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 7896107279136445759534) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 8560117987306438590472) (lf 7047258149) (lf 7047258149)) (lf 3309861)) (node (node (lf 57727649128485) (lf 100067101294636) (lf 57727649128485) (lf 57727649128485)) (node (lf 127557845983368) (lf 747682759421771784) (lf 127557845983368) (lf 127557845983368)) (node (lf 132507057823917) (lf 972859988790083606) (lf 132507057823917) (lf 132507057823917)) (lf 3514795))) (node (node (node (lf 4764917767) (lf 918841536836894748) (lf 4764917767) (lf 4764917767)) (node (lf 12148170899) (lf 138552827412566) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 11141341222) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 8781541992974418231352) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1135007169977540662) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 9297969753449839362088) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832803997) (lf 1107994370387132486) (lf 14832803997) (lf 14832803997)) (lf 8523620417)) (node (node (lf 1400995) (lf 1144046255204073539) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 9298167918430513791028) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 8560027917512914272268) (lf 7986798663) (lf 7986798663)) (lf 3522869)) (node (node (lf 128104447385737) (lf 11677581358) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472097464460) (lf 698136016963354636) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735787) (lf 891802890870849572) (lf 140203907735787) (lf 140203907735787)) (lf 3219847))) (node (node (node (lf 9740205152082650513412) (lf 86866653634590) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93091568025198314593222676) (lf 9371729701549977747484) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709622509781) (lf 1269808) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986913385) (lf 16509747280) (lf 7986913385) (lf 7986913385))) (node (node (lf 954862087519248516) (lf 1135014321366990912) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 417835) (lf 918826688195428392) (lf 417835) (lf 417835)) (node (lf 14967038111) (lf 1130538760896692312) (lf 14967038111) (lf 14967038111)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 123155772080156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 8855392024062220468288) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 8707601871202370748430) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162439)) (node (node (lf 26941055082509) (lf 138550545711156) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 1130494775464869902) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211049) (lf 8560181053094384680996) (lf 7584211049) (lf 7584211049)) (lf 11543273516)))) (node (node (node (node (lf 1335435) (lf 14227767363) (lf 1335435) (lf 1335435)) (node (lf 34637904994319) (lf 139650862661696) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308438262711230546) (lf 747682760361295894) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16175186152) (lf 8707691956389057855526) (lf 16175186152) (lf 16175186152))) (node (node (lf 42334217805837) (lf 918841537910636588) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508503) (lf 7084360459103108497438) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810587) (lf 1130534360702631992) (lf 1810587) (lf 1810587)) (lf 2056427)) (node (node (lf 1269899) (lf 1144026463994478659) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 9298122878036193493036) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 7305658325498614562824) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 26940786663461) (lf 98967321215016) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 1144037459110920270) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 135249863294996) (lf 68727060930605) (lf 68727060930605)) (lf 3424599))) (node (node (node (lf 11074117765) (lf 17047249022) (lf 11074117765) (lf 11074117765)) (node (lf 62125695688749) (lf 14362001486) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426781003799) (lf 11007123492) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 15570108464) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745222795) (lf 1135002771931029550) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 9297933724652820332584) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 16510050422) (lf 6241820749) (lf 6241820749)) (lf 1148555360443678910)) (node (node (lf 12953313437) (lf 1080981565829988419) (lf 12953313437) (lf 12953313437)) (node (lf 1564735) (lf 1144009971320078382) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645)) (lf 3326247)) (node (node (lf 31339370061833) (lf 11543363628) (lf 31339370061833) (lf 31339370061833)) (node (lf 13758980235) (lf 16845438984) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 9002839852772854530070) (lf 139104127590605) (lf 139104127590605)) (lf 3211625))) (node (node (node (lf 11208302727) (lf 963856087936163868) (lf 11208302727) (lf 11208302727)) (node (lf 16308920467) (lf 139653010145376) (lf 16308920467) (lf 16308920467)) (node (lf 135804116066455) (lf 91269867634726) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 13288210502) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1220629) (lf 918841539252813888) (lf 1220629) (lf 1220629)) (node (lf 11511056563710617616424) (lf 7379562412976084877352) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510338127) (lf 127553751547984) (lf 6510338127) (lf 6510338127)) (lf 8389402689)) (node (node (lf 88255274378863047984037892) (lf 86871887822876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 900819986267308086) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 9395896332) (lf 16577798375) (lf 16577798375)) (lf 3506487)) (node (node (lf 1044928033423917192) (lf 131953073193006) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 52232238784583) (lf 747682759690207244) (lf 52232238784583) (lf 52232238784583)) (node (lf 140203907735727) (lf 7305739405685070168100) (lf 140203907735727) (lf 140203907735727)) (lf 3359103))) (node (node (node (lf 11342520455) (lf 1080950779504255006) (lf 11342520455) (lf 11342520455)) (node (lf 103916265447589) (lf 7896071240443822080028) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008925627905638600) (lf 10402529328) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 7986815065) (lf 135254426697816) (lf 7986815065) (lf 7986815065))) (node (node (lf 100615985488019) (lf 918844280247222339) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 9298113868637915480104) (lf 1548459) (lf 1548459)) (node (lf 6510288977) (lf 1130537662861443182) (lf 6510288977) (lf 6510288977)) (lf 3260681)) (node (node (lf 88859811084653856798556166) (lf 92369580261406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 9298167925027583557696) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388457) (lf 747675608838094862) (lf 132506789388457) (lf 132506789388457)) (lf 3375437)) (node (node (lf 90673421238059478307651596) (lf 112162400469046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192781) (lf 10403037198) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210993) (lf 9076689887159191650340) (lf 7584210993) (lf 7584210993)) (lf 13087653934))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12885450816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 131953610063926) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 137998239399950) (lf 1728595) (lf 1728595)) (node (lf 7584194609) (lf 9076843009546522525732) (lf 7584194609) (lf 7584194609))) (node (node (lf 900812293645844612) (lf 878296496611885096) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702591025301) (lf 1008892084881047580) (lf 134702591025301) (lf 134702591025301)) (node (lf 778333) (lf 130852286480432) (lf 778333) (lf 778333)) (node (lf 7852597305) (lf 1044943972181082182) (lf 7852597305) (lf 7852597305))) (node (node (lf 819742003734659206) (lf 1135017065582231619) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564827) (lf 8264925065921484406828) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 6124994647185017716744) (lf 843877) (lf 843877)) (lf 3293453)) (node (node (lf 127005338443943) (lf 105563719991326) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575462789314) (lf 918844280381472840) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1080992019110232232) (lf 108861181181966) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457359))) (node (node (node (lf 1089541) (lf 15033720928) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 131954818023496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307530389) (lf 891797948437413910) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 135251071254566) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472325) (lf 1144008871808360492) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407855638) (lf 900806792127774750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 2056272) (lf 1728715) (lf 1728715)) (lf 1139548161054703836)) (node (node (lf 10478164998020038606860) (lf 131954482479182) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 7896026214343152943150) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 828737101985349640) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 26940786663433) (lf 117659019165736) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906183) (lf 9372081019704308629600) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091627) (lf 90170020102166) (lf 139104396091627) (lf 139104396091627)) (lf 3440987))) (node (node (node (lf 1543577607) (lf 783712101566103580) (lf 1543577607) (lf 1543577607)) (node (lf 62126769446957) (lf 117661971955796) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151126) (lf 1044925283906158628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 1044953867785797680) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9597722761) (lf 1080962874132160564) (lf 9597722761) (lf 9597722761)) (node (lf 9076653869361651826838) (lf 783718699374067752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 972886381565771846) (lf 8389369885) (lf 8389369885)) (lf 8523849841)) (node (node (lf 1843393) (lf 1135030262339436640) (lf 1843393) (lf 1843393)) (node (lf 4228309023) (lf 864790089736650804) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 6051171644292049518604) (lf 1892455) (lf 1892455)) (lf 3506479)) (node (node (lf 92919941079177) (lf 138550008840236) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052440094493458444) (lf 1044920334828765192) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8855504637150434525356) (lf 6789149506826970382372) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 1144000075715338268) (lf 11208417415) (lf 11208417415)) (node (lf 29140480991253) (lf 8264852999531353325596) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 1098969578946330662) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280365782) (lf 134153707094086) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 99516339626117) (lf 1008911880586788928) (lf 99516339626117) (lf 99516339626117)) (node (lf 864792845495992488) (lf 7527172394363048755240) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6376054815) (lf 138005084799056) (lf 6376054815) (lf 6376054815)) (lf 3195139)) (node (node (lf 125906229469349) (lf 100066027552796) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575609) (lf 9371846814931498893376) (lf 12953575609) (lf 12953575609)) (node (lf 16040911015) (lf 6125057700878335901710) (lf 16040911015) (lf 16040911015)) (lf 3473723)) (node (node (lf 11745468587) (lf 109963242962996) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465414) (lf 891797947766325260) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788374702) (lf 118758262374436) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 10940022812)))) (node (node (node (node (lf 1335429) (lf 13691543628) (lf 1335429) (lf 1335429)) (node (lf 1062952877763625100) (lf 112163071557696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 1130534357884059662) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 91264834207782) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624254603) (lf 1080971124227833896) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 7379454321087469649950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778323) (lf 12349300792) (lf 778323) (lf 778323)) (node (lf 7047159865) (lf 1071984262045827152) (lf 7047159865) (lf 7047159865))) (node (node (lf 963870386419851398) (lf 954875276826345539) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056371) (lf 7379562415175108132908) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 90169080578056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277077)) (node (node (lf 127005338427527) (lf 117658348077086) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 9298167929425630068808) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 738671705970737172) (lf 15906726091) (lf 15906726091)) (lf 3342673))) (node (node (node (lf 1409392645) (lf 16107044931) (lf 1409392645) (lf 1409392645)) (node (lf 855780147877691534) (lf 116561923440716) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 990910679573217428) (lf 1130531059885998102) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8389566549) (lf 101160438923312) (lf 8389566549) (lf 8389566549))) (node (node (lf 7527046286980775231620) (lf 878307492130979886) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669491) (lf 9298122870339612098590) (lf 135802102669491) (lf 135802102669491)) (node (lf 1663131) (lf 16846225512) (lf 1663131) (lf 1663131)) (lf 9335178535360133824700)) (node (node (lf 8117414155484147122316) (lf 139651063988302) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 8265006131814288850990) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1044909887320358920) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 57727112241161) (lf 139649252048936) (lf 57727112241161) (lf 57727112241161)) (node (lf 127557845983430) (lf 134150821470324) (lf 127557845983430) (lf 127557845983430)) (node (lf 139104127639725) (lf 6789149499130388987926) (lf 139104127639725) (lf 139104127639725)) (lf 3375457))) (node (node (node (lf 2617368583) (lf 878307490923020316) (lf 2617368583) (lf 2617368583)) (node (lf 11216124835161333678120) (lf 139652204838996) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 119311441748167) (lf 91269867372582) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 118759604551736) (lf 2023543) (lf 2023543))) (node (node (lf 9530605704) (lf 100060793167926) (lf 9530605704) (lf 9530605704)) (node (lf 3825655861) (lf 7379508369780556333096) (lf 3825655861) (lf 3825655861)) (node (lf 15101304989) (lf 1071965573368102982) (lf 15101304989) (lf 15101304989)) (lf 1040481)) (node (node (lf 417827) (lf 1135039055815114819) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 9298023803242437673012) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 90169349013516) (lf 7047274535) (lf 7047274535)) (lf 3375413)) (node (node (lf 128104447402121) (lf 105564793733166) (lf 128104447402121) (lf 128104447402121)) (node (lf 129757137707210) (lf 1130537656016338952) (lf 129757137707210) (lf 129757137707210)) (node (lf 62129856700463) (lf 8560036937906308562980) (lf 62129856700463) (lf 62129856700463)) (lf 3424633))) (node (node (node (lf 1122313) (lf 864777994370547742) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 8264916049926136627228) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 101158828245019) (lf 6510288981) (lf 6510288981)) (node (lf 1144050110474928310) (lf 15838576720) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 954848892909928580) (lf 1080969471201927232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565532881064) (lf 8855337967672552390696) (lf 105565532881064) (lf 105565532881064)) (node (lf 17114603743) (lf 1071975468972752984) (lf 17114603743) (lf 17114603743)) (lf 3449251)) (node (node (lf 8412526040113757855906) (lf 10469621788) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 1135012667535769664) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 7305649321597894688782) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 15772016811) (lf 117659824472116) (lf 15772016811) (lf 15772016811)) (node (lf 44535523156041) (lf 698140415144149006) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946281) (lf 134151425392676) (lf 62129856946281) (lf 62129856946281)) (lf 13087522846)))) (node (node (node (node (lf 1335431) (lf 639043) (lf 1335431) (lf 1335431)) (node (lf 34637904994343) (lf 123158187999296) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 1130531059751780372) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990184) (lf 101166210285606) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1155085) (lf 878300894926897196) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 7527055295275178770462) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 138001057972280) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 8781713156148537688168) (lf 2072827) (lf 2072827))) (node (node (lf 1286299) (lf 1080976073842098252) (lf 1286299) (lf 1286299)) (node (lf 9224227824150015983770) (lf 8855337969871575646252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 747672308155727880) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 8486322021408760414342) (lf 139648580960286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 9372081008709192351820) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 7969822183543728963604) (lf 1941613) (lf 1941613)) (lf 3539285))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664227982) (lf 138552156323916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 747687708499165220) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576213) (lf 13288128560) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9961593105863866925062) (lf 954858784151855150) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802102669463) (lf 7527046293573482151976) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 16846274670) (lf 6510321741) (lf 6510321741)) (lf 140204310388959)) (node (node (lf 86441664369572064459407374) (lf 1135023662652096579) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 8855337970971087274030) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 108860778528776) (lf 7315693605) (lf 7315693605)) (lf 3162407)) (node (node (lf 31338833158153) (lf 105564659515436) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 85221278351368) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 1107967979624464406) (lf 139104396091597) (lf 139104396091597)) (lf 3162467))) (node (node (node (lf 4765048839) (lf 85767142006812) (lf 4765048839) (lf 4765048839)) (node (lf 16308936883) (lf 139652339056726) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 16845684774) (lf 119311441649815) (lf 119311441649815)) (node (lf 65428660084791) (lf 1044936275599687736) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14161191059) (lf 900825483422752832) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 7379517376979811090472) (lf 4362543157) (lf 4362543157)) (node (lf 16980353229) (lf 1130538759688732742) (lf 16980353229) (lf 16980353229)) (lf 1024113)) (node (node (lf 1466531) (lf 1144052854756982908) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 9371954894725486215220) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 828739301008605196) (lf 7986798631) (lf 7986798631)) (lf 3359031)) (node (node (lf 128105521160329) (lf 116559910174766) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472097464460) (lf 698139315498287116) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192090799) (lf 972867685371478052) (lf 132507192090799) (lf 132507192090799)) (lf 3391869))) (node (node (node (lf 9740205152082650513412) (lf 107212987547678) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716973740197) (lf 7084360458003596869660) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441764553) (lf 2056240) (lf 119311441764553) (lf 119311441764553)) (node (lf 974953) (lf 127557845188696) (lf 974953) (lf 974953))) (node (node (lf 1237015) (lf 1144019869408149568) (lf 1237015) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 9298077839840896450600) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587295) (lf 1071984265065775208) (lf 17114587295) (lf 17114587295)) (lf 3178761)) (node (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9298113881832055013440) (lf 1728707) (lf 1728707)) (node (lf 132506789404873) (lf 8781388847497343172622) (lf 132506789404873) (lf 132506789404873)) (lf 3227975)) (node (node (lf 59926672416805) (lf 139650057355316) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434569) (lf 85221681004558) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 8707755005684329529380) (lf 62129856913489) (lf 62129856913489)) (lf 13087637548)))) (node (node (node (node (lf 1597579) (lf 14362632278) (lf 1597579) (lf 1597579)) (node (lf 61026184060943) (lf 13422411848) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400632852) (lf 85222217875478) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175169768) (lf 108862791794726) (lf 16175169768) (lf 16175169768))) (node (node (lf 9887797121270128132100) (lf 1008900880973979692) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 30239992635415) (lf 8855247890182446678046) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827027) (lf 1107986673805738040) (lf 1827027) (lf 1827027)) (lf 2072701)) (node (node (lf 1286173) (lf 1144026468625399884) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 9371954890327439704108) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 747672310303211528) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 31338833174565) (lf 100066832859176) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333810761) (lf 1144046255204073550) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722466349) (lf 9002983966861419020308) (lf 62129722466349) (lf 62129722466349)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 711654507528044572) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622121) (lf 15033172046) (lf 35737416622121) (lf 35737416622121)) (node (lf 65427317907527) (lf 891802896575283236) (lf 65427317907527) (lf 65427317907527)) (node (lf 139104664461493) (lf 118753162035248) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671480967) (lf 864790088998453300) (lf 10671480967) (lf 10671480967)) (node (lf 7010591510958326464662) (lf 6715398561528040243240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 16509788278) (lf 8389369941) (lf 8389369941)) (lf 1148555360443547838)) (node (node (lf 1581215) (lf 1135024762163740739) (lf 1581215) (lf 1581215)) (node (lf 4362592311) (lf 9298122879135705120814) (lf 4362592311) (lf 4362592311)) (node (lf 15638241445) (lf 129751499767816) (lf 15638241445) (lf 15638241445)) (lf 3375405)) (node (node (lf 57728186064937) (lf 116559775957036) (lf 57728186064937) (lf 57728186064937)) (node (lf 1053954476615417994) (lf 891797947497889800) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 9076626829067826954262) (lf 139104127590573) (lf 139104127590573)) (lf 3309929))) (node (node (node (lf 13355786375) (lf 1008892084880957468) (lf 13355786375) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 138554572243056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 972868789379727398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 118760544075846) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 46732801187861) (lf 105558351306816) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 7527136365566029725736) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 138004279394384) (lf 8523620447) (lf 8523620447)) (lf 925793)) (node (node (lf 88255274414891845003001860) (lf 92369446043676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 9371846809433940754486) (lf 17114325151) (lf 17114325151)) (node (lf 15638257863) (lf 891789697402585100) (lf 15638257863) (lf 15638257863)) (lf 3522871)) (node (node (lf 1044936279962468488) (lf 138550143057966) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028331806791) (lf 85221546786828) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203773485231) (lf 8560118002699601379364) (lf 140203773485231) (lf 140203773485231)) (lf 3383707))) (node (node (node (lf 13490004103) (lf 1134993975838007326) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447573) (lf 8855301932278463594524) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159866687700) (lf 16844980272) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986815033) (lf 129757942218856) (lf 7986815033) (lf 7986815033))) (node (node (lf 118209782145171) (lf 109964249645128) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 8265105207707556298792) (lf 1548443) (lf 1548443)) (node (lf 12986944728738600517712) (lf 1108016360619688046) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293449)) (node (node (lf 88859811120682653817520134) (lf 94568603549726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834057990151) (lf 9371954901322555981888) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789159081) (lf 78070694674446) (lf 132506789159081) (lf 132506789159081)) (lf 3391821)) (node (node (lf 90673421238057828838834188) (lf 12214452278) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716465226540220488) (lf 16845488142) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856716849) (lf 8560262117887677497380) (lf 62129856716849) (lf 62129856716849)) (lf 12080144436))))) (node (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674276) (lf 138550679928886) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 972862741193359374) (lf 5839167571) (lf 5839167571)) (node (lf 62129722499121) (lf 9076870031144286797860) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1006739467) (lf 783718705078321192) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 9298122869240100470812) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 134150821412912) (lf 761939) (lf 761939)) (node (lf 860249) (lf 9002983994349209714758) (lf 860249) (lf 860249))) (node (node (lf 963857191810515078) (lf 1135017070347386952) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056383) (lf 7084360466799689891884) (lf 2056383) (lf 2056383)) (node (lf 876647) (lf 7305586267904576503816) (lf 876647) (lf 876647)) (lf 3211535)) (node (node (lf 127005875314855) (lf 112160789856286) (lf 127005875314855) (lf 127005875314855)) (node (lf 963880284776317062) (lf 7822338331533634011208) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1080992018976014504) (lf 9530114062) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539279))) (node (node (node (lf 872488965) (lf 15033172035) (lf 872488965) (lf 872488965)) (node (lf 131403384971431) (lf 138551887888456) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007239381) (lf 1130512368188047382) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880243) (lf 1071947978161913894) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758603405) (lf 1144021519279570988) (lf 13758603405) (lf 13758603405)) (node (lf 93696104703966975552176150) (lf 9298077834343338311710) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 14496784472) (lf 2056403) (lf 2056403)) (lf 1139548161054703804)) (node (node (lf 85837127663780156267462668) (lf 138546787237955) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 8264961095818015064110) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 9127198728) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 57727649128487) (lf 123156577386536) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502125705) (lf 9372081028500401651824) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057873101) (lf 7305649325995941199894) (lf 132507057873101) (lf 132507057873101)) (lf 3490139))) (node (node (node (lf 2617319431) (lf 878300893853155356) (lf 2617319431) (lf 2617319431)) (node (lf 11215908654132681343016) (lf 123159530176596) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103367511405016791359471638) (lf 1044925281758674980) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1135041812513849524) (lf 1062977062656868400) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1171597) (lf 1080971125033140276) (lf 1171597) (lf 1171597)) (node (lf 9076653868811560468630) (lf 7895990182247599030312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1044943975603830854) (lf 15101305045) (lf 15101305045)) (lf 8523849825)) (node (node (lf 123158188507292) (lf 1135030259721961539) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228243487) (lf 7822284277342989189172) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 6051207673089068548108) (lf 7449944167) (lf 7449944167)) (lf 3178801)) (node (node (lf 128104447402149) (lf 139649520484396) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 1130531058946473992) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 91270471270436) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309935))) (node (node (node (lf 13355901063) (lf 1144021518205829148) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412517) (lf 8855148809891132719132) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401685) (lf 1130537658029604902) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280365750) (lf 135253218738246) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 117110136348821) (lf 1008911876090257472) (lf 117110136348821) (lf 117110136348821)) (node (lf 105565532897460) (lf 900812289685913640) (lf 105565532897460) (lf 105565532897460)) (node (lf 6375989279) (lf 135250333057104) (lf 6375989279) (lf 6375989279)) (lf 3219847)) (node (node (lf 99517413499013) (lf 105563585773596) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559225) (lf 7896125303430559924288) (lf 12953559225) (lf 12953559225)) (node (lf 16577781959) (lf 738668407435853838) (lf 16577781959) (lf 16577781959)) (lf 3506491)) (node (node (lf 11611234443) (lf 112162266251316) (lf 11611234443) (lf 11611234443)) (node (lf 100948774286038799349235726) (lf 1044920335097200652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788341934) (lf 127554355527716) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 13690830915) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 12885540928) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 1130538755930636302) (lf 16309199059) (lf 16309199059)) (node (lf 7583965233) (lf 972868784883105830) (lf 7583965233) (lf 7583965233))) (node (node (lf 11476787339) (lf 1135014319756378152) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 7527028273677414498334) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007699) (lf 16845832248) (lf 1007699) (lf 1007699)) (node (lf 13872483031964266987576) (lf 1108013059601662032) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 1269787) (lf 963882476215304259) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 7896071249239915102252) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 7305649318299359805448) (lf 1892581) (lf 1892581)) (lf 3162391)) (node (node (lf 6715398561535624495238) (lf 123155906297886) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 1080976068271784012) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 7305649324896429572116) (lf 16040943819) (lf 16040943819)) (lf 3375445))) (node (node (node (lf 2483134469) (lf 16107724912) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 117661435084876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406036) (lf 1071941933532561430) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566517) (lf 1044936275599491120) (lf 8389566517) (lf 8389566517))) (node (node (lf 1171471) (lf 918829992434565166) (lf 1171471) (lf 1171471)) (node (lf 135802505339063) (lf 9371954882630858309662) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956932425629850) (lf 15838961772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089087)) (node (node (lf 1302559) (lf 963886874261880899) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 9298023799943902789678) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 1107960283043069960) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 31339370061861) (lf 95669054717996) (lf 31339370061861) (lf 31339370061861)) (node (lf 118760746303624) (lf 698140414741495816) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104396091621) (lf 7305658333195195957270) (lf 139104396091621) (lf 139104396091621)) (lf 3408225))) (node (node (node (lf 4764852231) (lf 900805692213190684) (lf 4764852231) (lf 4764852231)) (node (lf 3691421747) (lf 123159664394326) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415315) (lf 828753601303609382) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523800663) (lf 127555697705016) (lf 8523800663) (lf 8523800663))) (node (node (lf 1204243) (lf 1008906378532118582) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 7822230227550390878248) (lf 4362543159) (lf 4362543159)) (node (lf 14832804045) (lf 1130534361642156102) (lf 14832804045) (lf 14832804045)) (lf 1040449)) (node (node (lf 1351843) (lf 1135039060579942512) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 7527172400960118521908) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 7305649320498383061004) (lf 7449927751) (lf 7449927751)) (lf 3391797)) (node (node (lf 101716168319113) (lf 109962840309806) (lf 101716168319113) (lf 101716168319113)) (node (lf 120960038027404) (lf 1107970729612066824) (lf 120960038027404) (lf 120960038027404)) (node (lf 69826438094895) (lf 828752495148138532) (lf 69826438094895) (lf 69826438094895)) (lf 3449251))) (node (node (node (lf 1188972292462395396) (lf 878307491057238046) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 93091568025198314593337380) (lf 7084333436405832597532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385289) (lf 101165472088112) (lf 5973385289) (lf 5973385289)) (node (lf 9372058511608756486326) (lf 15972810832) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 954862087519248530) (lf 1080971125838446656) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516147) (lf 9298059825442386935848) (lf 516147) (lf 516147)) (node (lf 15101321375) (lf 1130537661385048152) (lf 15101321375) (lf 15101321375)) (lf 3482023)) (node (node (lf 8412490009117514285188) (lf 116558702215196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 1144019866924728384) (lf 680003) (lf 680003)) (node (lf 7584161865) (lf 7969732108252646506510) (lf 7584161865) (lf 7584161865)) (lf 3522881)) (node (node (lf 8633859947400709554314) (lf 123157382692916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412365) (lf 738675560569667598) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 135250937036836) (lf 62129856946257) (lf 62129856946257)) (lf 11275624488)))) (node (node (node (node (lf 1597575) (lf 1597518) (lf 1597575) (lf 1597575)) (node (lf 26941189316623) (lf 131954281152576) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309182611) (lf 1071941933398343700) (lf 16309182611) (lf 16309182611)) (node (lf 132507124990184) (lf 828753596270444582) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 42333143932939) (lf 864785690951942188) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339772698647) (lf 783713201815928862) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 1044936279022436408) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 9076870068527682142312) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 1135019264605519939) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 8855355984270085161004) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 6789149491433807593480) (lf 1876131) (lf 1876131)) (lf 3440925)) (node (node (lf 8486322024707295297670) (lf 94569274638376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 1135024762163740750) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792478797) (lf 9002839851673342902292) (lf 68726792478797) (lf 68726792478797)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (node (lf 26941189365801) (lf 139651667968076) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106488855) (lf 90170355744804) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 655408) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9961593105864873598982) (lf 1008901980485607470) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 135801968418983) (lf 774711500119310376) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 16375832692) (lf 8389402717) (lf 8389402717)) (lf 140204310388927)) (node (node (lf 8191210140077751713934) (lf 1144030862041055299) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091037) (lf 9371846805035894243374) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 9127460872) (lf 7852564517) (lf 7852564517)) (lf 3227943)) (node (node (lf 57728185999397) (lf 109962706092076) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 828747552714588168) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091565) (lf 101165136543766) (lf 139104396091565) (lf 139104396091565)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 954848888547205148) (lf 9597689991) (lf 9597689991)) (node (lf 12282388627) (lf 131956428636256) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 891803996086911014) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975031351) (lf 1071957873766563896) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013723795) (lf 900827140743299136) (lf 12013723795) (lf 12013723795)) (node (lf 3825639465) (lf 7896026211044618059816) (lf 3825639465) (lf 3825639465)) (node (lf 16980353181) (lf 118757658394704) (lf 16980353181) (lf 16980353181)) (lf 1024097)) (node (node (lf 1351717) (lf 1144052852273938499) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 7896071254737473241142) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 828739302619283468) (lf 6912794663) (lf 6912794663)) (lf 3408183)) (node (node (lf 828755251310133384) (lf 117659421818926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 129757137707148) (lf 698140415009931276) (lf 129757137707148) (lf 129757137707148)) (node (lf 140203907735783) (lf 1044925280483147812) (lf 140203907735783) (lf 140203907735783)) (lf 3416479))) (node (node (node (lf 1188989886728839174) (lf 954849988058832926) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 101716973740181) (lf 864776895597117468) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 108862053597232) (lf 123709622509769) (lf 123709622509769)) (node (lf 974937) (lf 129756868477016) (lf 974937) (lf 974937))) (node (node (lf 47832447049751) (lf 1144019866924638272) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 9371864816135868874792) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 1108013062084804712) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 30239724216359) (lf 138548935098396) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 9298122889031309770816) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 9076536752677232869390) (lf 132506789404841) (lf 132506789404841)) (lf 3293511)) (node (node (lf 59926672416781) (lf 105565330604086) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192783) (lf 828747553117241358) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 8781541981979301953572) (lf 62129856913457) (lf 62129856913457)) (lf 11678277678)))) (node (node (node (node (lf 1335443) (lf 14362001475) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 116561655005256) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308436063486623764) (lf 828744803063103510) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577896691) (lf 11140726822) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988683) (lf 1080958476085649452) (lf 11610988683) (lf 11610988683)) (node (lf 65424633159703) (lf 8855256897381701435422) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 13288824902) (lf 1827019) (lf 1827019)) (lf 8389566573)) (node (node (lf 33537050976269) (lf 116553870327875) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074925) (lf 9372026947921477763116) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 7969741112153366380552) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 22542605918217) (lf 105564391079976) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 1144052852273938510) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792429645) (lf 6125057705276382412822) (lf 68726792429645) (lf 68726792429645)) (lf 3539287))) (node (node (node (lf 738671712145571973) (lf 878294296783290396) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 62126769446959) (lf 16107044942) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426780905495) (lf 1130512369127571492) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 127550328799280) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11745222791) (lf 918833285130903604) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 7084333443002902364200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 16846340214) (lf 6241820701) (lf 6241820701)) (lf 1148555359906676926)) (node (node (lf 1843359) (lf 1080987066810892384) (lf 1843359) (lf 1843359)) (node (lf 4362592303) (lf 9371954891426951331886) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 130851011411976) (lf 16443613413) (lf 16443613413)) (lf 3391789)) (node (node (lf 57727649128457) (lf 117659287601196) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 85221278613512) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 129752439291926) (lf 139104127393965) (lf 139104127393965)) (lf 3342697))) (node (node (node (lf 10134610055) (lf 1080949679992627228) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 139654083887216) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1044926383417786406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 127556637229126) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10182981059645083369476) (lf 107215269249088) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107974313) (lf 8265006128515753967656) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338079) (lf 130852286480464) (lf 6510338079) (lf 6510338079)) (lf 925761)) (node (node (lf 99517413531813) (lf 94568469331996) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 9371954895824997842998) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 972854491232206860) (lf 15638257831) (lf 15638257831)) (lf 3277113)) (node (node (lf 1044936279962452104) (lf 139649654702126) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535523106831) (lf 828747552983023628) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773452463) (lf 9002839860469435924516) (lf 140203773452463) (lf 140203773452463)) (lf 3408255))) (node (node (node (lf 11342520453) (lf 1135014319085289502) (lf 11342520453) (lf 11342520453)) (node (lf 134702859493557) (lf 7822338307344378200092) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311374647496) (lf 118757658394672) (lf 119311374647496) (lf 119311374647496)) (node (lf 958569) (lf 135255500439656) (lf 958569) (lf 958569))) (node (node (lf 100615985488007) (lf 963880277192015907) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 9372026945722454507560) (lf 2056381) (lf 2056381)) (node (lf 15101321433) (lf 1130538762373087342) (lf 15101321433) (lf 15101321433)) (lf 3326217)) (node (node (lf 88859811120685952352403462) (lf 95668115193886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 9298239982621621616704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110461640) (lf 7305739393590442262542) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457357)) (node (node (lf 130303739125925) (lf 116560447045686) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716473473078771788) (lf 891797947900542990) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129722695761) (lf 8781623046772594769956) (lf 62129722695761) (lf 62129722695761)) (lf 12215148598))))) (node (node (node (node (node (lf 1138821) (lf 13423108168) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 139650191573046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7718232147) (lf 1044920335231418382) (lf 7718232147) (lf 7718232147)) (node (lf 7584161873) (lf 828753594659766310) (lf 7584161873) (lf 7584161873))) (node (node (lf 9597722763) (lf 900827139132686376) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 9371954881531346681884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 138005084799024) (lf 761931) (lf 761931)) (node (lf 860217) (lf 9076843028238220197958) (lf 860217) (lf 860217))) (node (node (lf 963870386419851410) (lf 1144024269602144328) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466539) (lf 8264952087519248678956) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 6125057697579801018376) (lf 843843) (lf 843843)) (lf 3244303)) (node (node (lf 100617059360903) (lf 10603839518) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 963880277192065096) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449976939) (lf 1071934784022380558) (lf 7449976939) (lf 7449976939)) (lf 3178833))) (node (node (node (lf 1409359877) (lf 15033983072) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971407) (lf 139651399532616) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510599237781) (lf 85222218137622) (lf 121510599237781) (lf 121510599237781)) (node (lf 9224480056519836713138) (lf 8560262118987189125158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758734477) (lf 819750794189783086) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407757334) (lf 963857187447881758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 16846094424) (lf 1728667) (lf 1728667)) (lf 1139548161054572732)) (node (node (lf 10537312397) (lf 138551552344142) (lf 10537312397) (lf 10537312397)) (node (lf 8389107741) (lf 9371765740242601426990) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 74772159791112) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 31338833174537) (lf 131952670539816) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 10402881584) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 8560027923010472411158) (lf 132507057873069) (lf 132507057873069)) (lf 3539291))) (node (node (node (lf 4764803079) (lf 819740898585133084) (lf 4764803079) (lf 4764803079)) (node (lf 11216124826914795126824) (lf 131955623329876) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103367511432038939215052822) (lf 1071946881670430756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1103514964915290292) (lf 108863999754296) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1171593) (lf 1144013269854871604) (lf 1171593) (lf 1171593)) (node (lf 1515577) (lf 8264925063722461151272) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1044943973456347206) (lf 15101305037) (lf 15101305037)) (lf 8523849793)) (node (node (lf 303139) (lf 1144037461594194016) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 7896071253637961613364) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 738667307924226060) (lf 7986815079) (lf 7986815079)) (lf 3211569)) (node (node (lf 101716168335497) (lf 98967723868206) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285601153036) (lf 1071941932593037320) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 7305658340891777351716) (lf 1957999) (lf 1957999)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 810734798842003486) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412501) (lf 7379454319987958022172) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288983) (lf 1107976778201088038) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280234678) (lf 14496235600) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 117110136283269) (lf 1008913531800387648) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717040857256) (lf 7822320299542938452008) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523603999) (lf 138005219033168) (lf 8523603999) (lf 8523603999)) (lf 3293443)) (node (node (lf 125906229502117) (lf 109961632350236) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304824) (lf 963875879145553984) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781927) (lf 6789140487533087719438) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 15772000427) (lf 12080234548) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465358) (lf 1071941932861472780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983726) (lf 129753378816036) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 10940039198)))) (node (node (node (node (lf 1138823) (lf 13691805772) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 116561118134336) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295916691) (lf 10403086356) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 1044926379994775590) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624270987) (lf 1144021519011135528) (lf 13624270987) (lf 13624270987)) (node (lf 9002857884217955877012) (lf 8264898036627138740254) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825608356753915930) (lf 891813891691561016) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 1071986461069115472) (lf 1024123) (lf 1024123))) (node (node (lf 237595) (lf 1008918473160097859) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 8265006130714777223212) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 7969732104954111623176) (lf 1925349) (lf 1925349)) (lf 3277079)) (node (node (lf 8486322024707362447522) (lf 131951999451166) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933703852103) (lf 1135019264605536332) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943787) (lf 8560027921910960783380) (lf 16040943787) (lf 16040943787)) (lf 3391829))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (node (lf 1071952929991475342) (lf 123158993305676) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269653364884) (lf 1098963531296833558) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 1098979471933243440) (lf 7852433461) (lf 7852433461))) (node (node (lf 43433863667727) (lf 95668451000366) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 6420241649148895789096) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 16846258284) (lf 1810525) (lf 1810525)) (lf 8523800687)) (node (node (lf 10551960982613777399830) (lf 1008922871206674499) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 9371810776238875213870) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 101164197019656) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 26940786647049) (lf 98967589650476) (lf 26940786647049) (lf 26940786647049)) (node (lf 127556839325832) (lf 738675560167014408) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057823949) (lf 828744798566744086) (lf 132507057823949) (lf 132507057823949)) (lf 3473761))) (node (node (node (lf 2617434119) (lf 918820090991370268) (lf 2617434119) (lf 2617434119)) (node (lf 12282405043) (lf 131955757547606) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 1130504672680280102) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 891813886658396216) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 1080963973643788342) (lf 1543675923) (lf 1543675923)) (node (lf 3825655849) (lf 8264952085320225423400) (lf 3825655849) (lf 3825655849)) (node (lf 16980353237) (lf 1098987171132375110) (lf 16980353237) (lf 16980353237)) (lf 8523751489)) (node (node (lf 1368227) (lf 1144046257687216240) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 8265096207105371308084) (lf 17114341567) (lf 17114341567)) (node (lf 7449927719) (lf 7969732107153134878732) (lf 7449927719) (lf 7449927719)) (lf 3424565)) (node (node (lf 128105521160357) (lf 112161863598126) (lf 128105521160357) (lf 128105521160357)) (node (lf 129756131049612) (lf 1130538755527983112) (lf 129756131049612) (lf 129756131049612)) (node (lf 110620845065368920025317422) (lf 11006246948) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3187075))) (node (node (node (lf 1188989884648439812) (lf 918821190502998046) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93091568025198314593337364) (lf 8264925057125391384604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288969) (lf 101163324604464) (lf 6510288969) (lf 6510288969)) (node (lf 974965) (lf 16375513168) (lf 974965) (lf 974965))) (node (node (lf 954862087049461892) (lf 1135012667535679552) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007679) (lf 9371846801737359360040) (lf 1007679) (lf 1007679)) (node (lf 17114587351) (lf 1108004265991782488) (lf 17114587351) (lf 17114587351)) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 117658213859356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 7896161332227578953792) (lf 1630403) (lf 1630403)) (node (lf 7047028777) (lf 8560027918612425900046) (lf 7047028777) (lf 7047028777)) (lf 3547567)) (node (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 747682759824424974) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 7969885242734605287460) (lf 62129856946225) (lf 62129856946225)) (lf 11544059948)))) (node (node (node (node (lf 1204363) (lf 14228414548) (lf 1204363) (lf 1204363)) (node (lf 61026184060967) (lf 138551351017536) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327403610133) (lf 738675561106538518) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175186156) (lf 8560118003799113007142) (lf 16175186156) (lf 16175186156))) (node (node (lf 42333143932933) (lf 878307491996762156) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424767508519) (lf 9371729702649489375262) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 1071957876786708536) (lf 2056413) (lf 2056413)) (lf 2056435)) (node (node (lf 1269907) (lf 1135019269370642508) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 8265096202707324796972) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 91268592222216) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 1384489) (lf 95668786282536) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 1144031961552699470) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930637) (lf 129752305074196) (lf 68727060930637) (lf 68727060930637)) (lf 3408215))) (node (node (node (lf 10000375941) (lf 17046683715) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622125) (lf 14227767374) (lf 35737416622125) (lf 35737416622125)) (node (lf 47834326425623) (lf 828752501791981604) (lf 47834326425623) (lf 47834326425623)) (node (lf 134706483601589) (lf 14496235568) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671480971) (lf 1080959575597277230) (lf 10671480971) (lf 10671480971)) (node (lf 135802505322663) (lf 8264916056523206393896) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 16846323828) (lf 6510321693) (lf 6510321693)) (lf 1148555360443678942)) (node (node (lf 1302685) (lf 1008923970718318659) (lf 1302685) (lf 1302685)) (node (lf 9298023808193998979228) (lf 963865983540903982) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906709733) (lf 118756383326216) (lf 15906709733) (lf 15906709733)) (lf 3309863)) (node (node (lf 57727112224777) (lf 112161729380396) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 10402988040) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 8707691947592964833302) (lf 132507057627309) (lf 132507057627309)) (lf 3178857))) (node (node (node (lf 10134560903) (lf 954870333855924252) (lf 10134560903) (lf 10134560903)) (node (lf 16308953267) (lf 138553498501216) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164759) (lf 1130512369261789222) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421719) (lf 9003074058645175894072) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7748434236364146507923) (lf 918839882200670272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 8264961092519480180776) (lf 4362543145) (lf 4362543145)) (node (lf 6510338135) (lf 138003205521488) (lf 6510338135) (lf 6510338135)) (lf 1024065)) (node (node (lf 29140078370853) (lf 1144052856904466556) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 8855301946572114755638) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 108861046964236) (lf 16040927463) (lf 16040927463)) (lf 3424567)) (node (node (lf 1044936279962468516) (lf 123156980039726) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523139655) (lf 738675560435449868) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192058031) (lf 101166076067876) (lf 132507192058031) (lf 132507192058031)) (lf 3539325))) (node (node (node (lf 1188989886728839172) (lf 1008893184392585246) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 134702591025331) (lf 7822284264148849655836) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709622493385) (lf 138001997414448) (lf 123709622493385) (lf 123709622493385)) (node (lf 974905) (lf 134154915053656) (lf 974905) (lf 974905))) (node (node (lf 10256777044238822162438) (lf 1144021520621748288) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548467) (lf 1008898681950814248) (lf 1548467) (lf 1548467)) (node (lf 6510321745) (lf 1130537662727225452) (lf 6510321745) (lf 6510321745)) (lf 3227913)) (node (node (lf 88858040197222780681601030) (lf 139648446742556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 8855446067257749012544) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789388489) (lf 6789149494732342476814) (lf 132506789388489) (lf 132506789388489)) (lf 3342663)) (node (node (lf 90671650296583557193433100) (lf 109963377180726) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750395977) (lf 1130504671069667342) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211025) (lf 9002902910864219226148) (lf 7584211025) (lf 7584211025)) (lf 11677491246)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 117661166649416) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308438262711230484) (lf 10403102742) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16443662547) (lf 127554489745446) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758472331) (lf 1080971124496269356) (lf 13758472331) (lf 13758472331)) (node (lf 93694038668630720082395158) (lf 7896071241543333707806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056415) (lf 16845946950) (lf 2056415) (lf 2056415)) (lf 114852565098911132447113276)) (node (node (lf 10478020865789331144716) (lf 117653516173379) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 7379517380278345973806) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 8560036922513145774088) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 57727112241189) (lf 109962437656616) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 9298167936022699835476) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 738672805482364950) (lf 68726792233005) (lf 68726792233005)) (lf 3359067))) (node (node (node (lf 1105927) (lf 774704902311346204) (lf 1105927) (lf 1105927)) (node (lf 35737416605737) (lf 16912449614) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 972867689868099620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 129749620490288) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11745353871) (lf 918841538447507508) (lf 11745353871) (lf 11745353871)) (node (lf 9076653869361651925142) (lf 7379481348182792060968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 108862053679174) (lf 8389369933) (lf 8389369933)) (lf 9408965512754617893054)) (node (node (lf 1581213) (lf 1080987063388209219) (lf 1581213) (lf 1581213)) (node (lf 4362592287) (lf 9372080992216517935150) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 134149546344456) (lf 15906676901) (lf 15906676901)) (lf 3457325)) (node (node (lf 57728185999369) (lf 123156845821996) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162573) (lf 972862740790706184) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167116) (lf 135249997512726) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3195245))) (node (node (node (lf 11208351879) (lf 1080971123422527516) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579237) (lf 139654889193596) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 1071947981182058534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323383) (lf 129755660517446) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99516339626131) (lf 954868679756505152) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719529) (lf 9298023796645367906344) (lf 106115288719529) (lf 106115288719529)) (node (lf 6376054863) (lf 138004682096720) (lf 6376054863) (lf 6376054863)) (lf 794689)) (node (node (lf 95119098552453) (lf 95667980976156) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362543153) (lf 900825483825446976) (lf 4362543153) (lf 4362543153)) (node (lf 16577847527) (lf 6051198666989325418510) (lf 16577847527) (lf 16577847527)) (lf 3359035)) (node (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 61028331806735) (lf 10403020812) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144046262788374758) (lf 108862657576996) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3473791))) (node (node (node (lf 13490004101) (lf 1144001175226966046) (lf 13490004101) (lf 13490004101)) (node (lf 101716973625493) (lf 9298077833243826683932) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687688) (lf 118755510911024) (lf 123159866687688) (lf 123159866687688)) (node (lf 958521) (lf 134156257230956) (lf 958521) (lf 958521))) (node (node (lf 118209782210711) (lf 1080973869248479299) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 9372080988917983051816) (lf 1564851) (lf 1564851)) (node (lf 15101305049) (lf 1130538762775740532) (lf 15101305049) (lf 15101305049)) (lf 3195149)) (node (node (lf 100617059377319) (lf 98966650126366) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 9372026958916594040896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461608) (lf 828740402130911246) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359055)) (node (node (lf 130304812884133) (lf 117659958689846) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716473473078771784) (lf 1130512367651176462) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129722695729) (lf 9076770951952484466724) (lf 62129722695729) (lf 62129722695729)) (lf 12214362166))))))
set_option maxRecDepth 524288 in
private def p23484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ba0b5c14d02d505b60a6816c831b053c0c645918d321642353c6930d4d1a9634986a48d471a4c351438986de0e2212dc15304b505a60a68168826b045409a46ab8d261aaa768c0631da111662b284589de3018c7784f0586aa3c12784c6951e113b260338ec88f6301340298d628417008428d8190840f081c17c820a8f4b123c17987b10f493eee02d8edc9f7302140594f2d834a3cb27dbc05b1f6b158476e42c3874a0dbc22882c29d470d4475147b18f621d927d9c059038e3dca39cc7670e713cb60a482170bea3cb2795cf2b0ae13ec62af85890a513b460a782b91da13d6e7ad85709f5f0834083812d01693eb615882e88f9f053c1588567031d1dc63b887cf0de601ba7b9c14f1ee53d162b28f448f1f1f543c74ead9d5a0d827d5c56705623b820bdc14902f53ea619883129d83053c7604f5982923d62760c2af1d813e9e2a58f629f4b01841c54f738ace3dca7d1c02700e13e8623f813d020d3e7e0338eca8cd71bf433585709e9b01947a64423884612b21c3c55b06de0e1a22cc36f00ca11641c44387871a0e1a3dfc7d10f7d1f063e487c09f0b3c8c12347c382923e12019c03301051cce39987cf0de601b23afc7db0ebe0bca387c70f0f861be27cec38d01053cce0d38f329ec705240d18f629f3718743314f998a6e162430785c29f2f15341f0837e9f2b0dbc2ad83a7070d3e4e0a78ec09f233d3c0594f8f8656080a7c6c37f1f1702cc7c4c7070ee53e1e183822a9f0b05e41258f239e461cca7c1c2f904551c363e7870c9f03115415981069eff0acc174427584f609d41894f7d819e03da7a6c55b06de0e8c7a64f7b8a3614740104f7986d20a747aa8f651ec33d843ba4f259e4a000215bc62106250ad615a82b706253dde3078f7085b30d7c16c4193829e064a03bc017015501d62c485c2800301d400080769eeb085c2e74f738562064a7b8c5890bc13dbe30785570bc13db630785e09ed71c4c38f4f698292154c14e817a9ecf156c1b783a3070d3d960a4855502f53bc62ae8ef09e67052414a8f3300e93d8e10a817888670da42a8843307013d863d487369ebf12741e54f5d8a3e179a7adcf190f6d3d6610b81789da7019c7694f57853a3d1a7aac551087a0e0237dc7a90df53d4e02b80828587159402d838885830b0417f82c29ea314e42c04f0f828e3c3a7a3c1491e8d3d3e39a87078f921c1a7a6c45307113d2e004800502053d26002810480e73cc40394f478a96013c0bd438386de0e0a148c061070d0a3614882f705193b060338ec09e8b11441c1410b892e12441aa86ba820f042c00881069e87053401c81688c930b5c4f046458c92144432246bd85fa0bd435e473f8f8e1cfa5b9c62d0c5e2dca7a0c2b90566075a71fc61d0c850ab615682ab06251ef606881048cd71d9c3de46678cce146433545eb9c7e39042f58e3c8eaf1f343ab4f3f8ca219345034f3d881a189a793c0471e4d3cee00985289e7315541bfc36906fd3cde1b4805307013cd60a785630a513cce0bd8f318bca1bca78fc3931e3d3cbe0e3856300b20642395c0710e561f4437a47498f921d22796c57102f23cae2f287b69e471f3c3a24f1f9e3e3c8c0384f299e321e1a793c36906fe01c4792c7711e471f3c37947918f9a1e42790c5290d2e188c2564f1f86d20524399877102f619441c04f1d8aae15fa78dc2cd14091f2e17987690fb61d7a375c6eb0f953c663e787709e2f126425583cc82b3051c0ac4f1584561782789c45f08f93c4634b861f09593c3e1348531005e056a786c63d0d4d3c2e06880ea9e1313cc1ad86bc9e0f13341e64f058d2a13bc33086ba9e0704441a280af02613c0631c86330a511aa634a834f09d61aec2af832d09921aa42c480f09dff13ac77ec695069e1af277dc4431df31e643904ef789a61aa2078c6930d4e1aa430e853d0a5103b6076800901e11b960a680350a820a040e6816e8dc7000c37286e29deb16341dd4ef386b21afa778c14f055e07240c94eef8a620562776c3550d713bae12b83129dd3034408446bf8d2a1afa3aec7c30eb93b9e20584ac9dcb302c60484ac9dc71f443954ee18c3a19a276fc55b1db9024608c8090870b0dbc1c24edd86de0e1a769c36f1da53b3e1a683668e3b3b3c38e4edb87ca3b6637687229daf1a5435e4ed58b12177a769c569070d3b462b38192832b053c0ca4ecf8fb61eaa766c1e304610e2e1b7838a9d970dbc2b4838a9d93053c2b481948e031f24380477f8fb61dfa385c7c30e153b1e30e86408ea3131c1e646f18de21d42762c4c906623b0e34986a89d8315a40c9479b8f561e563ed87948f071c4c3d646ed8dda1e0a39ec7d50e791e6637587988eb31e6c3d887589d7f134c1e94ebd8e9e1f3438a46b98d2a1ae275dc5890b813ae60f1822c8b0b15642be45838b0614342c24eb78a32147c2ef4eb58abe1992759c15102a60c4a758c1e304113abe1dc84ac9d5b1dac389c7d50e253aae0ae832f04051d363ea874c9d530dc41b984ac9d4f1194202841a9d4b09cc7504ea3849e3a860f1832f06253a7e08784c302411ece12682a28bcb1f3c39945e38bc6145c2f2476d8de21db2370c6e10f66142a3a0c7c70e8110b6205842c8fa71f543e94e9d8ed23a6e3ed871c9d331f84392c7b10e491f663ed87d88e330cbc10246ef8dde1c6274bc3b70795) (q (ReplayFast.packedGroup 6 0x17a429b87d507ba352c6f38085077e0ff23eacdf70cde37e20bbcdd70cfe37aa08ec0cd00b20e2408e40cd81a200ac6f088fd019a03246d180491bbe0f740bb847f02860ba41498d4b1b9e02146e28555042a1f523e1c2f5058905de6e288fd1bae373c0d0817687fb0ff405940cd9b8a378401588fd032e351c0e98d4900921f0c6ec8dcd07ba15540668c3c8f8723f40cb8d4703a605de6f0802b1a92012414a81770f86373a0bbcdd1042a18341af81769a9336946d08d9d1b3e01343e14d4791fa047608e8de09a87152c2aa8df0987b085478f40d181a23782384c5590b010ff61fe87090f1508466ce804b1b4a369c6cf81a5042130ee58f80f516612d8659b80f516412c2e2ac8f9a94373bfc6ed8dc3034a3732068c7db00b61f1c0688de28d1737c46f7868b1bb123f602d8384909b016c3e347bd89e604d23c3c4eb0a011ba661d8c3d095910ee18382c48057378402b802b001200c421d86e9020a04b43c387bd1ad20f7402680b11b8a3b442ae8191041a02d4383877306fe15446f647bd80ae10ec3e38dde8dd3015c21d87c7005600246f087db11fa041221dc6e9087637841258d688877378421d8a1a816301347df87730e0e02c405a8085042a351a3d8cdf11b8e06946e8478780fa00aa374c057070904764268dde81a30e6c6f2402b80ae378408e83850056020c0cb81cb03a637346e18d671bb21554025821507ba0342015c0570106015c1c2811d1bc21ba4064802b038e359c6ec82b387ba286a015c1d70056377c1ee8d6f056635b423f813d1f0219cc6ba42b39ade075c27c8a21027a041c15986791ae91ba60cb8057070a04746f08b611a86071c064878704970f746ef40d182f21cd438380b3019b02140648d488057065c068802b0496033427a847f043100ae6e0802b188a357c1498ee8819b092c2338a1e80571ec41b48d651b82351c0a48f39188a0214015877705261ba406681088f0f2d8458580d107221ec46e587bd1aa1092e1258d6f1ad6358c30585078a0e3ce2125c24b07fe1e1c2f28f191ae637c479c8dca9ae71f346e387b10fa315241bf47cd809608542a5817884971f443058dcb0aaa092c3e68c449ae31e241ff4d439bb60e446ec4b619ade0e446b54b0b9ba20e446ea47058a92182c1bf85079e520ffa125c04b042a05e47a780b4823b015c6f08385023a141c7a9819703960324382824b14360f746b98d650c1a0d7c6c48d431aca2d8430782071ae207d45854d89828611fa622cf3918833d847b2424b9ad6371c6e8804b042a183412547059ea61c146e747c38c1a1f0a382c057070a065c0e580c90e0a1ec46b481cb032e18346e287c38aaa08541af87c28e0b35ac6e38dd101a2012c10a83f3049711fc09e810706be0a4c0bbc24b1e4605da283cde1023a015c1c280830192065c0e585070e0a286c1ee86891ad91c161c28d6b01a20f7c6fa8dd10e0a183c3068a228a0f3784283838f0f6235b46e98d4f1b920f743dec215010a155478f45078d1237ba068cd6b1a9a02146e38dd1042a012c28380b301a21c1c0848735052605da08ec0570106015c62087bd1882362402b83850876310462280c9023a0f746b7867b1ae9047608e84ff08fd31166228d899e823e82622cdf10cf637e2620c43b00ae0e1450d8c4107ba35b43458d6e988337c43458dee8e0b35343828dd08f7b1ef447ec13d08fd10ee21d884d8722379221dc057070a377a10cc7b11ada374c6e482118aaa08540a5cf0d1e710476343836901e637546b78c41188a380c6a88d8f009a1544042802b06fe1dcc3bb8707016602c41088219025a041406686e9029623f421d812f0e3e1b9c18a811d02562132382c2071be607d44da45079ba235ac6e38d8d1a9a052410a804b0056021405987050e0e1cd40bb81790526141c08480cd0dc5357e3d88d8b1abe3624796cfbf0aaa08547864eb79d6e198a6b9c3dd07b635ca78fc0b31e9e05e2786c7770e7205e277fceff1baa06846e54eff835206ec6e04eef8ac606423edcde3071e377a3eacf9102f91f466e8860b1be11f3609687c98526041a1c4c56907111f1e2ad83888f6b154c78f47a98a963cb23d3c0411f4d1e8e0228f628f43014c7bc476f86d23d520a3c1471ddd1d9e3498f0c8d531aa477f4121821e0482098c11102611a7e347869e82b7051c0ad4123821e048a092c10f0249047e087811e82670444099412f822204ba0bec14902f905de0a4817687030da41c04179829205e2358c6910d610df61b4837c8eb71dbc3ad47278ede1c9a38dc76f0e351ba63b386e88e131d9c38446fd8ece1bf2001c7a900051dd63d487748e071ea4381477d8f8e1df23a7c7cd0e9d1d8e3ea87628dcf1f54373477b8faa1dea3b2c7db0ec91d4e3ed87528f131f243c446ff8fa21bfa285c7b50a15123e3d3848e8f3f1e8c24747658f3e123a3b1c7a1091d0bce3b282f28ec31d8c17946e78ec20bca001c6e700051ba637480029f7f155402983dd06fd3ef62b083829f2f01347cb4f6580a63d92148c36f05213cbe0a78f2e9e7b1a5c79e4f3980a63ce235ec4eb0d793bd61b88ef49def1a4c77b4f0389ca3c0a787c1b51e1d035e08b80d68c4f1a5c31341ed82a207b235bc6950d6d1aee34a86ba8323053c0c8418f829e063a1ddc371077504ae089812a82e305340b8416f829a) (ReplayFast.packedGroup 6 0x752119c4ef0d7508be1198301045d3f3e0f081f89f9b16cc1e54fcb8bb23f127e4c53b02e13f1e2758fc586b23b5a7e1c4c91d853f062b3818e9f73104c06b4faf865a3b0a7c4c49308b904ce27383490caa04ca22cc45907120af274cc4ef1df909c618e815705aa09c2099c0f50d623a640994743815e3e22111c743044505ae29f816a8e871c943a14fa983c208e40fc4fa7866a3b0a1e2c3b5078901d629e80749f43196432f8f9b8b623e562d385289eb3132419984eb06aa3b0c35d8ed70b563d627bcc3331ef10276050809d00413e4624e83d08de31bc43c94f8b89921a9a7c4c34309c603d4328813305463e063ab87209ef313247964f638ac6063a7b0c5d906b208b47adc05f04613d662af80f09eab02f41154f538f261bc41384f4f8e361e4a7a0c3b507cd3cbe02f80209e5b16d47614f298b6e029c1044f1f9db20f9a3efc55f0cc51e162b28382887302bc27286910b9a0f9c3c087850dda1d8c39387df026610e43584f0d89ca03d41bb8edb02653bfe3c884189deb0d341184eb7884212b2751c24d0ebd099613281fa9cff036c0924e058aba063a701c77d0e2d38062a0816a9bff05fc1154dad8a7605aa682c0650709340e6d68d0500a601446814d059b5a34640278d049b5b010c02280471b5937f601a816c9bf306b46a74df78a7239fa6fac5e10a1e15f26f9c55502f137c63238641049e3ea2395c72b1a9d37066e083128ec300a43958dd48e83152c022841502f609341a082230e821d826f7c54b0a62182c2b8475986b613cc35d473b89d61aea10fc0611f6902ce02f80b2843b14c4014854b00821bd43798ee30bca051c0ad87a7082a05ec126831d043a087c3af873b03f1110e3ac84429bd706bc29a826b1bd5363e01d8d8e9bdb07140b74deb82b61cc437d806c9bd300ec2a0828502dd378e51e83ed14a937663cb843e9bab14c46a74dc781163bd26e2c549073200a4335c5310cd537062c781ec9b4f147c28786469b4b14c42a285f50e16353a6d1c025008201c2335c66b00e1113e227844b0959037606e815a9b3f09fc0744d518a8a17cc1ed8d509b3b153c7ac40f781ee10c41c54d8f839e14ec13f816e9b1b019476f4d758a9a00946ba4427876e164206ec42701b9362e0388f3102f135d61ed8f269ae7156c6b8c3a30b0135be2b481909adb1534023802507b635a63b8837e9acf01043b88f969aa33d6c1bf4177809605da6a7c02d03e205626a5c54102dd351e01a808295ab0cbc75847c9814e0f3a397c53b02d91c2e77187b90ae11c161ee8704886b10d41c783808e0f064c0c8816f1d4605b2219c05b1f29109e385872e88470b1c160829515a910562a581ab02f10f563aa82a2879f0f3c24a83d482971554029821707b6052a08ec2290ac60652059c2291ddd02c620a862501ad01262138422805735a405880b303960164064855d0322083401583a9071a378438383dd0866013408e80491f120df2219c707009a37841ee80b10166072c02c80c90aba0644106802b07520e3476884331a9e37fc04285511f1910ce1ee804d1a9637b40428f8b08651c1e059802b074e377a0e3c60d07f504766f184351b4502ce058802b071a378408e83dd009a1f247d980c9038e380c6a88551010a0dfc3b98707016608347978e01043637520e3cde1023a0f74026802b071a15241bf87730e0e1f240588059038e03246a38dcf1ace3cbc10680489acf352c1ee80850d1637a23e4c7c91bc9358e1a583669abf1cfc3b047c98d0e375a345c04d1f2e086c7c543fd8ace064208ec0b100561a2c23083a507fa04747d986731bf10476015868b074a118408e83fc8d1702c43458fb30f9237c46f786791bf1353612b8f3c8d171f2434540499b46352c0248fb89a9307ac2944d47855e3ebc0c64c3d8a2e16fa3e4c0b100b23b2a39cc58f011302240f643fd87fa37c41d48dee87fb0e941d38dfa816302c46b440cd88ce293a05ac55f1d6d02c66e280cd009a00ac1c68de11f7e1ddc39c85551b9e08540be83dd0ee61c1c05a80b101ea28e2058c0cd009a00ac1c68de11f7e1ddc39c85551b9e08541ee87730e0e02cc04280b10f9202d2066cdc51bc200ac6ef804b074a0e9c06480cd1a9e37ec6e983fd010a152c0d28c3c819b012c6a28de50a9606940668c3d010a352a6a2c6851ba9350e0968c4589ea05123e4c12d0f9205f250fc5570a6e183c2bf43fd9bde016c1fe40cd80b60f7c066838b0cf215942b08e0491fb131c280484d86aa0c4a3eac4c90d451ec62b0838a87fb0f7c1c585611bf90ace0258f2c8497049c0764219898e0f2a066c3df07161584700402b9ad200ac02c8389019a37841598dde8423038406b411d8d0e3762015cd69019a3784159802a816303246a2402b805621346ef402b9ad203340158de111fa084406480b107ba1ec44cf40b1823a2b943d88049143e10d40588dcb1b821f546e440b1943e01246a18fbf01621ddc07a873902fa08546e7421191fa03340158de10496047402481970192084450f8049086a08641fe8dcb1b821f562a4860b06fe11fc3b984f51ae10ff662280f5016108466f88dc71ba235342a58177810a30f208ecda507ba0842068c21502f103366b480d1005637840668059071204740e5855d01063d440c88031041a368c02481771f6611fc2c1858109ea))) (q (ReplayFast.packedGroup 6 0x4644588f7b00423b740408884916312ac24c83cd00fe01f45618abf07d62b02457cc371942010c638830d022e0c0c08c88b10ee208ac5808bd917a22f5c0cc83dd042a2b0c4578d6980fa0082580c303061a1dc411582fb186e080c6508c7118722fe462881f107ba08545804c5b861a0c0c62d48b18ee222c264bc1f1187122c61868ca118e20c0c4584c379942010c638830d022e0c0c08c814d006a00841c38771116308ac7fa88b117eb0f745fc4771818e010a2b5c3a90b010e1e1b78c9c8087010c650411d834615547934043976e30140218c71023a0e1c6548fed0ad60fac37fcc9d008e0f6c1ee8cb117f2162430785570bc208a48068c508ad72edc1c3856b17c60e4c63886ff0a9a2f9c80780ca8dff011c6b4456b976e010c1de811d070e32a47f68c9d072615ac7cc8d6c8ad704741c38ca90dfe2edc64e83931fda363c17d830d040605347f6811d195214dc08b81191246032c01090150ad51bfe3068c7080872edc1c3804307263272021cbdf18e204741c38ca91fda12ac18682fb0932010c0aa81af04060f3464e8f991aea32c2021c02518e204741c38ca91fda12ac18682fb09421264253804304061ba402386ff03721dc461b46ff9aea325a021c387193a009402387710085057e6588ec117f1010e02384ab09320f34021802518e204746548fed17ea06e40388d750dea1bdc37f874901363fec0e2814d022e04647ec85890c1e155c7cc85e102be05741068021117e0b4c1224ffb9fda31c408e8ca90a6e046408a80cb202a030410682470bd215fa760c0b318a12fd60128bf51d823fec79c8c509ff70f6c1ee8a1f1fb312ac18684a1060612642538119022a08b47fe4ec18a6e323c6c7c60f1adb35b46584c8f8aba15fa5fac047032e07140e78c4d1f7e15546c58bf4808731c47f6811d070e32a4255849903de010c37b8789079a3e6465885fb07f60f6c64e4c378956128424c84a70dd230dc0238c8f03923bc47b98c170ede3122647c0471762323a64bd013188d323e6198fbf0aaa362c5f6404398e204741c38ca9182a011c022804318aa308c7788c8f0372000260ac02500dd1c366238c971b1e305207bc043019e01bc379870d01ed0e1e08e838719511f1e0e48a1e870f3fb429b83870942129c7fd81c91d8235cc7b9845d1fb21f1a803cca5073a32827fdcedf07463cc617d830306ce126425085011bab044c08a8144870f2edc6388387034631426d2c0711e6236721c3cbdf1b4a0e1c6ea4ff786be322a399c0450e6636726eacc711b4a3fb429b836f09560c3408b82fb093204641e68dc50b12183c2e18203029a00840af8a1e9b8b3144012804500e21bcc2f28d9d1961369608e8ca8992b06e464a4ceb97b2317c62a868b17dd316e1168ff6980b00945ef4beb835e06e461b4761839215fa396c029004a2f5a342c5570bbd15ae0af857e823b0474157cffb176d04765ef8c71176e33ac6388bb7023a32843058119022e05341b78021095612641e6856b037a044c4d38a3112e6057c04c89c0823b31c45db81bd0d0a0abc08e8c391baa369460287310e5a1bec3058beb19b90abe01281bd023204542a480471e4e1d846f08d75055d15ae6388bb717be316c67542af87ba311c5f68d8b018208a4619411d837a15ac25584a10932129c37487611b4a01140208043199631545fe8c230166047415781dc9b4732746e28c3899d700940de856b0232045464e8ca10a923c9c6ba83dd19622fe4803900a98b71a146d18ca4980b06f43b08da5008a01046758c5b201230126d1cfed18e22edc5ef856b0c3217a4396836f0b12158461c814d0a7e14a4339867d1972187465a4beb804a368c03880450086406c60c900917d51cb60de81f11baa1d84396804100861d24123820d20363fdc5f5502597ae2f8c6e2c0471b891a2e04283e10d15408e0d88dd4a043011c1c0501f8b123cd280ec19f1869406e08b811508a604120b2c165040540660238045008631d46258ec118353dee08b81191ef5405e1108c4aa02b0c341818119022a155c2ae822d0181404e29b84ab0932183c2c49011879a170a7f6cc711fda32b216cc29305b101b6021806c8137021404d4fed9fda2f7a807c04702320454060822917b240360d185551b15402e6548c51037a01142a58d8a99ab0e341cf821f1989330e66a8cbf073a330a66ac393072e33527f6c1f505f60c3410484ab09320f4c7f689b6a013046408a900784520302802c06b0195400e0638230a0033b8c3a34fff983e322c1578f4a9efb010c7be4ffd81823b922a7c2170a9e01141238f2302f13fee1cf8ca09ff33fe410d821518bd3fe625584a10932129c5f782171dc93fde08c811501813fd6628821517f13fc608b81191fe13fce040857b075d362e08c8115018208346c54ff182da0534289802097633fc40cc81af17613fc661981a3175d3fbe7f781b1034a30ca7f7cc43033231727f6cbdf077e32823b3c4cf06621d9a7f5c09902453fa62d285af0a513f9e1f684b30132048c7018fe0885314f42144fe58d323f4e2c684ac850b0a147e94fe386e20f2a7f0c4b307893f7e2d685a30a513f7631a863b0a513f6e28c850d0c8d3f661d883ad0ab60e2a7ebc17f045d3f5619a86a69f4f13547d34fcf863208dc7e74f5585f20bd40c08f549fa715040b84fd18302) (q (ReplayFast.packedGroup 6 0x3bc45d68a1f178e1d8476b8bbd179a1abc33a8d731776117c3e74675979a19d45df466f80621c140cb866f186a2fac778853709420c0c50f8761188e3b5c62486af0dd235cc33a8c3e8dd331246f08c47182e12ac2508499094e117c37487cf887a0f6c5cb466f832e06cc0d78c6d143e19bc3b0c30d06061f3c7ad8f728cdf0c0c2508a1f1dae32243b0866f19091d866448ef10aba14dc3b08f510c1e320c3578a95074619d463e4a959906322460d84a1094e31d422f8a97087a2e5a382cbb1189630d40ce8bb28a6b2da43668b9a88f314fc100816c806311e401885348dcb01ec21a453598e2322c0d08c5088f3016421a413384420f845b08a94806300c421a8057183d00c609980050062010a0bec117023214842918020826704cc079819709420c0c18484a7086a015402c805b02fa14dc23c853507521c24162845f1b120ba229ac0f30942129c22d8c51033200aa23cca1f0a6e016c02c8055049201ec38444358192010a124c4a101e6129c22f8303061a08ac63c8bf318ea312c6418c8916c6088421e8b3682fb3fbc640901d189504ce0cb853f02de04cc0b6415f8abe1782099c201008609fc372853f029a065c24c84a7085e057c03d813282bf010c03d8c710086016c02c805506060c341158043007e2b640af84f50e09057e181830d04561204628815f042a2732099c499094e10bc021805b00b2015401f801503de03cc2508309143e1c2422f86270b0617a409985a706ba050c29484790a8631446388ff904921d142f28f1902fa0a746728cd1086a33ba06ec53504d60372574c1170232053c03380208cd706741cf854b0cd52ad605e8042955f139c098413382663fb2458c39319a9141e02f80c082672abc580804300ba017c181830902660e3455a413396022abc021805f00c201545db805d0026001400a80ad0bd204cc2838ab911621862572cc7919ba2b4e6ce8c589163010c01f8005022e0bec08984a1060612641848115028a0ba417584f50a0211dc162847501d62c2c602828f00e21cbc37b81ef0f122b4c45883fe95a731e466e870b18b12ae6250872d86063b5a283c13309420c34181822d0bd20bec24c8af3151615cc76b872d157e29c428386c115722daa283c23b0da231e463a8507189529c65388b6c957f2a5c0d18c5907b6315254bcc7907b631d2538c23b0dbe31e463a8c4b07b6141a396c2c70226045455f8b3914e22cbc54b84e506360cfc09886d71d362cfc3b485b50e5a0d8255fc2fb09321b343608b2d1573168c3538fdd05d52a8e07a8abe826712841868303045a0c2425381150c3214dc3848ed7058a117c0998ab915162a8c5488b1f166230ec55fc65518612a8e08a85cd16be2a8c5c38b59047603d460d4a8b9906068c62f4133957e2a2c5728aef15a62ba42e6813297bf32041cc8c7497af2b9455f80af15152f4e603839117f92f4659a8b6387be0f746654b5b80ce35ba59ac4ab094212642538c011dca0f6c5fe4b0180862c0402c80ca9603032c0218057155e0c0c184807b156b186429b8709058a0ba2557c5e9061a0c0c3078043007e2abc0658dd500b2016c03d84f504562ad45808b35180e33644428cc507ba2b0a59acca10322267a580cad90e0b1c1462a81a519892b6660381a517dd1c163828cd907ba2b62382c1a50e0a316256cc88513a11c161c88704956b32045f98c79189631d41ee83910a0d2abe0218589155e010c307806100be01545db8af3075e044c05e805d055e299c55a8ad8855f0abc6544af395e6312c0de8c5c95e7068c0d58c8095732cd45b1823b189605d45ad4ab58c1e16242f4804300260054181830905d20b142af85e70cb214a47f4853f0b6222b436b8ab901322bca557c05d00be004c00a82fb0606126418486a705d60ba47ee855f058922be1cf8cbe915b40945f2489180be032a3b8c1b918991cb60cb872f17611c2e10b8f851b390e1e08b8113004e1cb46cf8bd282bf327465483951949010e6508043070e053c638811702322f7c0af81970396070c385836f1ad11c2e654860b0322327461c8549204614c4385415f912222b40af8191872232720afc8ad11220e1c3b88563032208345ef85c702e632740af8549009a02141ee8f8c915b0e1c021814f0ee2158c08b811906de2ad401048919fda1dc450f8ca88ee312ac02183870932053c1e688ad0ee20bec18681c304063fb403e88ae8ee332840218387061a0c0c3b880351ef622423b8cc7100860e1c4568771095612640a783cd1fda0c3417d8203115e2abc2b48ab580fe3b72557c8b1156a32a40d88c38916332741ed8cb0915f045c08c80210a26148430c85c28ee307bc3b880351fe122b60218387061a0c0c0e5855d1123400c0c84771992e2f7a1c3c77118e23fd41c34885980e085462e48418b123dba1c3c88506060c3411582fb186e080c08983871122210404c8f1711590e1e6508c71110a0c0c186822b115e0bec61b82030086045c08c8b01070e0e3401088b11fde325c03e8aae916312ac2508499094e2f5c4584b0198e20c0c186822b115e30dc02184ab022e128424c84a702320e1c0108b011fde35b41d38bd09adb3fbc25584a10932129c5ebcedf17a331440cc86e8960301fc03e8abe910b0c0c186822b115e30dc650804318e22f8c5ec8bd117ae066410a836f022e) (ReplayFast.packedGroup 6 0x2f9a054c3750f9e3fe46f94037823a3c9c2a68c5e804731c40118037015201cc0a58c9d1962359c5fc414b800a0436062804281530004086855d000a010c65685370b12183c054410d98a200dc0028043195a000429b866f00e604342c4860f0aae02a60548589001600340a3c2fb09322a2c2ef410d82e6008c0028c5b021a2ff4600814b18110436022817300e21bcc2f28f191b3a2b947df8cca80e732741c98ca0806f0014021800100e63d9c2ad8039006e008c0058005001a32b429b810c815316fc05485c0821b401c022866f195a303c61c8fa30e6637ac3798cb1196a17942c485290c3a32e42a987a31b162fe2039c00118a201cc79884a7000a32b425081c91de21f1c3b0845d1d9501ce0028f66800301ac1578ca91942084c039866f050a0e04002803700720004638860b021a402408a8c39181e14c465885450ae21ee43dd8ee30df63c3c0368ffe821b182c01c803706de19bc6568c39181e2fe4298804100e21bd437d8ee30f76056c2b8826b0a8e151465a8cb91962162430e853d1e690006337800100e60e0401c8285012630e462880450a6219bc37a8ee302b6051c18e86fb0f761bcc2f2810d1bde19ac20a8ba70be6078410e874087030a14109836f0cde045c08c8ae907020e1c03886f30bca31c461c8c51029a1e9c010806117f10e1e08b8119007e0114010814d18650e06039828504260dbc574866f070219bc37d87bb18e237bc628438180e2011402080c517dd0a16109836f00e601ac65680230052009c5748c39181e14fc23c820102e209fc0ed421380e619bc6568c710426008c0138ca10c16368c607853f040205c4142827f196a1a0c6454213994219bc64e85491e4e03145fa40738cde010c3bb900500be01cc457821317b2315462f8d7518b1084e3378043200a017c0398777115e084c602854b008600fc33780710de6179420a8381042e31d454b8f268703010c01f866f0a9601c437985e502f60a4c78c830300ba12846658c2d0f420e0467d84311dae199a109c043007e32045f28c5d19e600946d2407380e632b42c48043200a017402f87770cde084c55a8387198a317461487a102be33d21c3c777200a084c021803f0cde0e1c39b86fb180a01c21c3c66f0eee40140398ab5195a1624021805d00be057c1c38c5518463d5c66843878086401402e805f007e0e1a109c8b119b20e6465f4073995a1624021900500ba017c3bb803f00e60f5c05e821287af17a4021900500be1ddc009801500d619bc65681131fd214a429f85b1075e22bc0ec88ad14ce2ac404c8ae280e719bc2af8387198a2f8c62a8c23197e3344012839f00e63d5a1c3c66f070e00941eb8a7118ba30a43d08cf487af0e6403886f31e320f5c60c8c270f6a30c21ebc76f19710e1e5f28bd517b22fa41cc87a08427010c802805d00be1ddc01f80050cde2b64109802517ca2f545ec83990a923ccc1c38bdc842719bc021803f0eee401402f805d195a2b6428c85890026005408682fb0226126408a84df19022ea45388c5d18523364038811d0aaa1e841eb83d90de633d42f28f1901e205e47b28381041e084c14d80f5086e1e9226fc519195a17a42c4804300ba017c01f866f021a044c2508303022a0e642a480711e4e1bcc37d85e51e321eec2f383810ae22afc35d84df0a5e18745d58c8518c630bc67084151e8e10dc1eb820f04260a6c07a87a592b2264426183270f492b666628be318aa308c65f8025073e01c437985e51eae334433e861d199d2afe2c48013002a2a5617d8499151703c425083030d7506060c085e0915f22bc1cc8a7187263362457c8af198922465f68f97188d1dde021806b0ee30184065467598b20854600466f995a065c337877715e6224423c804300ce065c3378777112211e40218af300be19d40de8c070ee233141ee8cd88ceb19bc3bb8af3032e224423c804300be31d45f9867507ba31e2448c891190206dc61a4891837a06bc621477780622eda3b8c66f0cea06f465446758cde19d40cb8bdf18ea320480c81b70a9230d41bf84790eee2f6c37e8c148ceb19d40df81bd18d919d664a8c808cdf065c3378479008600c45db867511221dc233ac675032e00c45db8a1f0ec21ba662881a318e119d6538866f032e11e402180050e5e14dc0b7801500622edc0a68309094e1ba464481b90346326c63382810aba189c33a4a718062065c3378479176e010c031806500ba287c5458a9514e231d40d18c54952b2fcc0d18bee94e3010c02e830300c60c3411583e113a23fe480b47cf99d6312a33ac5370ce91ba60cb8031176e12841818309094e1ba42ad855d0aae117c1628a8b0ee229c417481430d5e1f3c23f4a7180622edc374855d060612842ab86bf1516156c35787cf1986289a3e7c5570aba156c0188bb70ae60c0c25086bf15162a5455f85f917351ba6337819708f2010c002872f0a6e05bc00a814d0612129c3e786e91e611dc65388771189529c60d181a718d91f3e337819708f2010c002872f0a6e05bc00a8031176e0c3417d84a106060c243e782bf15b215fc50f85810bd208b476b8a8b071a0e8c1b386af157e29c459c4ad9861a0c0c02f818f143e08c23e7c14d0a6e0c2425386e98502189c33acf950afd11e601c84788cdf14dc018819709420c0c25387050cde2ecc5d781ad176a)))) (q (q (ReplayFast.packedGroup 6 0x84a579c1fd05112ba634987591e1213cc2af88908f4b1e945094ae58d260cbc2e7820509320a043554ad98a3614842ef4ad3801a007c0754ac5865e18ec2dd86a4958706e40de81a31c2d2afe0d08d1695770c9c74f4ab589de3f12551c5890b9d2a5e12782ba8faf1f5c34f4a958aea14a2545c5590d7d2a260ba82cf1c0d29c67b18fc10d711d061ac874094cf0d5c75048858dae22124cfc6610d7d250619887ce927b169421348b18bba3bca3a0c5dd0bb61d02457c5b7040d22b62da8fa691233aa407848858dba2e823e7c5b31ded1f3608b82511d411f1e3698b768f7b3f3c3dcc73f0e2d038e320828a81bf037c07180208f6b0b3450047a7899a0f2a3d2c2d713491e8e2c482048f43024c0c04777860e0be4186872e8ee3293407a898c8edf094c313476185120a2c01d816c8ebb24f44a085288e9309440104741865e3a8475982530a51088e781834504451cde2ec86188a8f197c2a34733876e0ee40f6472f9d663524189472b80721cba37bc33d0ded1c367c080848dff0ba437cc15d03b11bde19d8b248deb094c18946f38a22143433445cf865e173a372c167040d1b8e74e83608ceb005c084466b8c4614a2333c3b10756016c1c5418d80b206322f9c1e3065e00047528202811b02340f645cf840a09ce13983128aa7177429445478cb214a22a2c33f026114c62ed842683231c9c0c8450981ea138c097418f865e05740c7828e89bf128c1e541dd82c60772253c1e30e3110de0f18204886b174c2eb8528882b0d0c7864041872201021fdc3231fcd0f661f68fe080db009c03640d1809603421ebc32305490606193818080a7014c6f943898a6e37da1c3c1a50f990e061b78f4480a301443b7430987c217bc2a6821b0b0e173a0a3c53f028d0bb61968fc285b313547ea42af80ce0e22153c34f1dfa3ec435d42a589823faa142c4c11d5a3faa124c4eb06aa1aea10ec5d91e11084e77d812e84030c0417a8204838f0d446ff4191876a12e4247418f860e0bdc0ae8204810f08b411880871e5d0606261812282fb16f477b417986b2176435c415989ca1aec35b83390b8e3c7c098414b86b61ef20a3c039040205c208ec1c11ee502a629e901e810b0a9c17682a480bf011420a404180a6354201bcf2b02f1009602e80c0800300045db8037086a016c012803f993a32941c78ca0806f19bc21a807b00f2267a012c037004a016c21a4025806e10d4012803f0cde0c34181811500b20154115805f197e2ff40c8804080bf01545fc866f007e00941818059061a0154115811500820e44650404180f22f5a012c025198a00045e18c810cde0c341818cd9086a016402a804117a608ac44283dd00f22b0a01fc6e5007d010602c805518ba0acc603403f804a0eba014c67518f10096000802507522eda012c025005200dc03c8582806f00045db4029800200da012c0010cde32b418684a106060c24253860f1dae00942ae85590aea08b40148043176e015402b845f058a00fc7fc8249183500fe08a8a8915922b145518aba8053000401440258002009401bc043005303245db4025995a14dc0008bb700f21602000c025000201ca011c3e1197d000603580010ee2010a000c0c5195a0dbc0118ae900020c34181822b00be00941c680011b1a0dbc0118ae918e23fe4181830d045600941c684a1061231448038cb11e8a1afc162802917f2307c65c83df053a2c82014cc2719ca0a743578b26804b00a464e8025018a0dbc0118ae9006e01140208bee806f0c0c1b7802315d20c341158c71007e05f40128001195a156c3378f6d006d00fe0128001195a0dbc0118ae918e219bc1868303007e0184115803700bf156c7bb40379962328408981190bf600dc0f780ab077a31446ce87350f120fec1ef8bf8806f1c2c628402580d6010c3b8866f18e200a40218f17007e004c00a8cad000214dc0358be3004a01c437985e50196017c62a8d9d199616243078557015100a601b8c05006e00a40428c388153177c05485be810b32b40008c710cde04746508c51056603145fc4037810a00dc02383750cde031403886f31e32051c59a8bd11f2e33720a3c66f1e4e1534658411d838a11e2042c037195a000429b85890c1e02142df80a70b8102160008557195a183c2c4803718e2008c29b81130232021408e85e1041a051c05583bd008e19bc03886f70f1232b429b85890aae04741ba8ca10dfe071a0a3c0470cde32b401b80710dee1d2463881ef0402091c6388001028e18346f04147808e19bc03886f51dc60dd465681590a06328437f8f26823b005479d40858aae183c2c485250a4e051a01bccad0002010c00a8013006e16243078557028e0212054c589152902160218cad000200dc042805f0a6e155c2c4860f008e19bc03886f70e921bcc2f28c71061a0bec2e081ef0406178410682451be6287c0e7835f189902162ab85890c1e0c341818f15143e155c30785890302010a01bc0470cde01c437c875d0de63c642f286f500860da46388023195a000429b84ab061a12841818499094e00dc11880a90aba018c08e85030a1215345f38ee5185a1cac04288910dc607146f680cf031e097416c870c823b12ac2508499094e3c9c08e8ee507ba337208ec3db07c2300201bc04700e21bcc2f2804300be00dc08e83db15a50476021805f1b8a) (q (ReplayFast.packedGroup 6 0x330410f8c0280bb31d434b869316a231d46408c83190e01140cb8c751902320c3dd86fb0f6e3c646ce83870a9605ec149805f041a32cc5fd87411eae308402e8735193e31742188ee900e2009c608474199661a6434a87411979321e2978197008a36742a5817b0526017c10685710bd2321c33886970d2a32f475a8cb2990f1a542f18cf8990b1a5c3498b5099071a5c349867d190e2d461408b50990331d40e78caa98eb1c9463a81da98fb1a5c34a86630cca10c41498c4098eb323463a855918f927de4fb82cd141131f633b8cbc98eb053429d86990d2e14a4349869510721b044194c4198823172130c6990d2e0dbc1304c6d8d3212a4188849f092e32f464f836f17d9319e2ad81da98c7114c6824b3199ce19ec6494b21993e0e4465147358d321a5439a47e187be2c8239ac5610bcd1c960e687250e691d062af85e68e6b074465547318cf632f2392c687191914be2978cb68097012c0d28215006f152c01b470389ce0d1c78185cd0e4a1f82380c0af1661026e34a8740805b00b40f8809b0e021c0c28187311bf11c06068809b0e021cd262fc0a5079d31762aa8f36976300445d84c5b869e0ca41b347838f0613ea62cc4c71ebe140262ac32d0d4910b626284710859314619687ce989b0d6435c4c278ab60e0a213c5a9084d2e5e0578f1e8a6307ac2984459861a00042c982fb041103de01380f6810f2e5c0434439869210e2211c0f308450a16191828480cb019422c4c239846309a625c3230245312600780050155082e0a7820a988f349c0ce8e0a957f2afc70981a31a5d2afe0dc8abe834f349470481a71c51310e2b48528987f11bc5134c3b86621aaa61cc2ff05ea0a22069c0d301d530de0cc81af1a3530ce0a68c32881f3b240ed4211881e084260cc2531831305e5618c16986b0c6c0914c3382a20812618c53f0b8930be2c9800094fb12dc25984b114f930b6191823f050930a61988fdd0d55309e6e98e0d033a34a2561cac3184e06940dd8d14984f2b0c68f81a11a61308e6118d1d0332343a611c1af0346372260dc27f1835290e0a68a4284a3028c010421184a2084260fc53f1bf9306e140842e94ff12d425b84b314fd306631b8f3c964f18dc3b04425884a3ada146c28d05160cbc0b64a43829e075235fc3550d7d0a3e17f82f5051d213638e812e84f3119c2358a4284e709e413941bf8d2a093c42641b793360b344ce41a9983206a460d819f036e2c9a0d4cc19037e06a45934c1b9a1206ac6e14c199832306c0cd81b3164d306e70b819d1a6130666ed8dcb034e344260bcc171c0e383c0df8d12982f305c69581a91a45305e0d581a71c593056233846b16dd1d2675987490625303e28c850d0c81302619d82a0932f08fc11b899681c70a2c30e8b6101c5301e26b843e8ceb003c33a4c059ed614225b5c35b16d50a9604c859b054901d616c80751f4d2f4e0b58f43079d19be24c8bd30cdd30062678f010d4d2ece3178bb297cf09345f542a986260aa41154b9f830a076a3b8c7711401096e12d8be696a315043214b4f969e2e7c5a84b4f8c5a2d3a5fec01704aa37025b6c35b02261a5419a8b6c8cd73aa433584ac96d7045434a8eb316d52eee6a28dd284bf0d0c5dd41f7863e12f473f4125821e097c0fb812497eb0bc44b84b4f8c562d3a5f9ce0102d61a925f7c31704dd0a7e20884ac841f083c14f4bed8aca3c825aec34306922d725f5c1e1063a1b9a190c3210d3d2fa628c8f5c97cf18842a946e385921b8a5f2c33306252a562bc8a9497c714fc2df4bb3863e2ecc5de408f811e0eea5efc5ab0b76151a574c35b0d2a04547598ec30b562ba25cfc62f173d2f761a08ea297b700e4352426d849a09b212dc525003e096a0bec33302f9075e0a6814f03ad2ece06d8bb297b316cc35140858ca202125ebc6cd16a52f562bd861a97a7164c7d7499f865a1a9a3dcc355133d0d4e1a582df06cd09a606d862f04dd09862ad852881ff0d4c07f41f784d209846af81f684bf0c7412f42f181b62912152cfa90f720a92131c26303ed097e38887170ebe1cfc178825f03ed2efe29f8bbe979b09541894bc78a7605ba5e1c0931e0d2efe01a816e840f14ec1034bbd863e12f406d81208a130d0c2844bbb81ea138c1518f81025d2ed629c864297673af4137471b89860c9c38d81808073082410280391a95154e2ed8552976300140754baf9e160a1a5d6c331001a3f745d5c28b00760a22375c6eb0e412abe1a48aae88db29142368a208f6b1ed45094ba983be171c1184ba78a3e145c3344ba39f8a1ae42778ba18ace19a25cbc151029e08b25c3c4ef0d7d0a1e1438b6102d9060e29f85c081fb060c11740f981fa03e40104b7986523b3a37ac6970de922162b181928f8f22143e38b7896c713347734b5f96be2d8a5b6ceb316d92dde3668a5896db13540898fa715d216247844b6b89a63bdc2d48ae896c72e8c3668b7896bf1b045af4b61850e15041454b5f8dae2dea598c1e116611f863f086b096b31ccc1894b3f89a616cc35541f98f7207e259cc53f1d752cde02e810289e313c409a40ff89e203fc09a4b318b96088a3ebc7b903ed06d60da8e0e8e371c6c3eb4b2f869e0d9a596c53d0a721842593cd151a0e06d468f493d8ba224f2592c4a5092e10aa58fc4f31d512a2e2ab8a8a96031944202821389c6) (ReplayFast.packedGroup 6 0x1760648d5d1bc207c471d40558a1a145c2e1405181a214142d0404d97ea2b3a022cec31f4e13240a240418992267a01dc11b028900de1ee83db181500d6026803700a23e4c14980670ad2017401a806b00aa0c1418580411da60e2c1d8845308a211cc61582bf01ee304c01d827f049605a2020c14d009a00dc0e2854100ba0ae4026803700a23e4c158843c806f0104026805d006a04d402a8cab0bfa14b46398c53008a00dc3d4820d0e6a32ca020ccaf029a013429f805d008206ec6554035808200d402e8c9e806b00d4026c041193d012e1ef8bfe806b012c6558bb9006a0dbc0998697029a01c402f86810cf233dc67f804d029215947cd405f86de1a642548311093e125c0a68ce919da14fc3388bed19e100d602d803500a205ea025c04b018632ac02d803500a232cc0bd814d0d2e1a641b785610a52150402f417b874a020a061c04b06de1a6434b814d178a2f242b085290a822f2c3388681179e05ec5e0404b977204d42e38593026601540288cab18e6185429685ed0b8e0c3c18281ab018608c45fd8b5b0096314a0d5c593061e0bf41048be1077e07d458a40378356011401b41bb870e31b209ac0411982017466d81350082330402e8cdb06de1a642548311093e125c0a6854117da321459841498d321a4c618413599c619c43408ce702f6335a059c8f10d8223da029c6990aae1a542ef404d8d321a4c5f140418266015434c86970d261a540a68ca3026a32ac29d8041195e16fc3078cb307b605bc29485590ae6014c65e4041826a32ac65186990d2a01042f485ed0d0a32ca020cca3008232cc1ed8041196615340268135195614ec651813300aa1a6434b814d029206ec1df87c517c21dd41bf8047037901060268593026a32ac29d80510d320c3c34b82fd029a155c294800d02da082402880b318a6010463981a3037b030c5dc41bb826a32ac29d814d18e606ec2a185570aba32cc62985871ee906ee34c86970d261a54294816f924e1b044954149971a2e0c48485730a51013609a8cab0a76328c02a814d17f60f740268773029231ca026c04d0d2e1a541bf837d0a8615442188663197905261ee86990d2e1a4c34a87890f820ffc1848cb30aae14a449386c5125504d60208c7300a206ec0de81a5191a2ee462980591ee610f2029c6af1711010602a8051194601046088de900a632ac2a4852f026a2f8423c8caf0bfa15c43db8f19029203145fd4149809a0f743e841358126014c0288041182237a401d816904fe0ae2029c13300aa014434c8693029a14ec2118caf079616fa020cca302660dd402a80510d321a4c0a68041195e11e429f85bf17c231cc02983cb075e0524659868b0269052634b869302de1b04446814882df1a5c34a888f0293407c62982b3026b031c5fd40538d261a5409a404181b2328c099805500a21a6434b86930d2a05342c984231956152429685fd0ae21edc020888715da2b8c575859f156218540b780531e6a32f40a48c5282df015402884970d2612942a08167085e070465b4041884601541ba83af008214342a0816f197a152c63e8c528a9732dc6558fb30d0632320b7c42302dd01062118cab008210f61c38cbc82933c642f2836902923d9462e86530caa1b8457f859515e901062118cab0a5a328c34c8697029a10f429485670abe314c0208cb2887b108c6558ca30bfa164c028861b1115108e099805500a21a6434b8693029a14ec1e58423197a1564294888d1112165c4454423829a014402a853b0796328c34a8c730c0a2bf4647864f0c9a310462943cb8d321a5c3498695026a15cc294888d0d82223a130c79b09f5014e78c85e50d321a5c34a888715de14a42b3855f18a632cc79c85cd00a501c62a0807083832bb45738631159505be1c38caa80e3014434b86931bd201c209acaef0d822bb2038cb250c81015602a807117720e4c651407180e2327a099c0510952125c1e68479079501560288055006a2f1c0388b21195501560e0805500e2015c02c8015071a014434c830f0d2e0c14185814d04562c840998cc117fe315c6128c771992085429d87090a520b146698557053a1f846664133838201c4590816f00ae016402a8015071a014434c8697093e125c252814d195614ec2948135183604ca09ac50d0e123c4a099c50d16420c14187822b093e04d41c6830b094a0aec6558c2118e61c242ab845f02662fc45fb8261181904ce0998c4f18d2318421e829904362c8a099c133193233f4130c1a1087a108a0e0c38d04c105be64f8ca3071e329a0b4c051061e0bf40b4816f0a7e0822038c38d00e22ee402881c080e3017465583a10d2e1a54653838700e232f21c3c67b0ce232346428cb684c301446a341c180b6351a02ec14d0a760982028c05100ba05340e08541193e071634c869706de310a0e0c05d038a070415ccc8d19561a0c65b40518e4a2ee402e81c5195601740e08c8d073215240cb8f25204210c402e839900a2308439886970d2a159c15c866c80a310c434b869500a232f42b3866280bb31d4640805d190a19f4632417b8d2e1a54038405d8e4a31d402e8c81190a19f45e540718aca1144331405f996e1a04653405d98ea321402e85e50f6e32040cb852f00be0e7c651405f8a9615c4639860b194501760228c81032e01741c6839f073231ec1c38d9d19be))) (q (ReplayFast.packedGroup 6 0x2ac0de4029801a006c0e180ab005a047441384eb0bb2034427f806b01860c0c17d830d000231e435d859306be186c1028c91039e3eb401487f88387047441381bd83a2034208ec6cb037600b2074c0e9023906ee074883883570ca4106411d8dbe1b2c47b402d95b20e6456c802d098e04d461780c2805b00b4416881507de203a035c0150855012677086ba805b06f408e8ad9005a00341b8801b009206ec0d5806b043202aa0d5c4c903860bec7614049809206aa182c84b112e0f5c46c41bd823a148428985c10b262b640de88270002070a0dec1a700932b6434a802d0092050c0de83050b2611ec27780011d510c160de8143023a209c7f18452837b050c41383d90092050c413802d023a04fc182813b08c2134c28184fb0f5a1c4c0de83d307ae106a1e9c6db113d01ae34a84eb09fe148428985c106e23aa41e98cad00d62534450859b122d01261f38ad90d2a00b424f8049099e30bc7d7449f823a148428985c1093e13141ec8826893f127c265c143104d127e08e83710f4e114e29085130b863ebc1ec43e795b213ac1ccc399104d0f6636a86db1299047608e813f15b204740dd81aa823b0f6441386db02390f6608e8ad9005a13fc0618c790c0600020e1c4c9018506ae0d38826823b2b6408e882710be00b423085c70a42146c2f0892309b2078c1ac84b70d2a1b5427d894d0f561eb40d583330efe1c4c3bd8913076a0f9c056822b0386024c09183d906360c7c2c988ed118a2b9421141c38a36144c00a800d0086032c10181c30e0d047656c802d0a42146c2f081e306b20744062822b09d6005407b82fb000231e42c98143040a1aec476811d06be32420e8c4eb0d2a005402181d08857031427f804301850dce01a820483a313fc754404986e20dcc024842503a107d619181f502450a9619182a488470cb41b3441b8db6217a0dec6db122500b60de802c87ff1b6c41341bd8a36144c1b783ad037a0eaa0d3c6df034d00b60688827005a1b6c480439981d21b6c4164305896e12c442b427f873234d20b8c35904fd046e08a83fe81d31b7c40280e90236007c00a84cb02760c140b881030a0a046c7338305900a04ec62880e909ea11ec2778efd1f96171c22987ea82e33c1420d8e6681d3201409f813b0a06046c34a84f50a26007c00a800d0a4a0dcc00d849f0a8603a4217842b060a190c230817118a2378421180ab09f6010c3d68ea90e2613bc23f81330a961524441883d07ae22222a5c8bf11260f5c422454982ae1fca2a1c7670995127e402813b0922133c2668efd1f96171c229849e8a5f1bb43d784fa8a5b13b4781450586de0dcc230827909de116a281c4d909ba21ca276c71d09f51296266842e8237046c2528c5109971b5441944a5838a1b54478449f8daa21f224bc2db18b511ce0498c4a88a7137440787f9102a10f678183b5015e0fb478f4423896e12cc428441b88ce207a1ffc695163d0f2e2d98fa6878b12f43178ea687170ccc2da86a4870f0ccc796437f82ae08fc6e641c589a607121becbbd1e9e106a188c23706170784111c0af04450c261f783c4860b144c29286430c8e0ae626782b18b6a3eba13fc5d90461097e2da8436848b1b743ae412b866a04aa106c2db1ac50746267842e83830934165865104bd06ae1b885bd014e3afa0d3c6db11d903460a080d102862012068c0d102ee1b5c41940d18382069c0d5857b039613247bc80d1038a0744366886483a31b3444788a51102246c16b823f067e0a120e5c6cd0dae255a0e2c3711f9907060d5851b0a260dbc0e0857c81a31324349837106e603420e0c3ad037b02042bf41bb8226132c06141ab86de0eac0d3c02d034e050c46a41a7805a069c3668906834f00b4275850109921b5c482417789921e1a068c115041901ae03589130b3e227a035c5970b32226201fc1b10332389a016c03f035606ec0d3836f01a201ac71981d31c8e072c70d81d1037a065c72c80c70192360c6ab817707d600b20d3c36f01a201ac71981cb1c3607440de8197034e140c1b780c70192360c6ab821503e207046a740d1807e01ac1c781bb039638742aa803f071e01ac0dd8e35039638740e881bd032e069c03580c7019236146ac821501a207c47918244834f00fc03581a70377003400a8f9d00d5069e0d5836f03a6069c1af8e33071e38d20d5c36f035639741cd8e5883570e541c78e68834f0dbc724838f1c8d00fe03581ab038a06ec0e98e371c960d7c0e281bb035601ac0e98e4b03a206f471b836f007e09fc158867f1cee0ae418281a70d420ccc73a81f3112d0c16289852511e2190436a88e7098a030a0d3c2b1034e399c3e788d907d6237215cc51b0a4a23dc33186c10d9623c447384c9056713a428042b1835601ac0e281bb03a6392c13f851b0a4a19fc73b82b1165e0d4c33242b1865a0ca45da429383e21c6a13fc6771cf1069e0e281bb071a069a106c4ed095907161b78e5a8383400412241ab86de06ac72d41bd86de1f6c6f041ab835606ee73383911ce506ae1c6851b0a2616020d3c5130a3615f20bdc32b1d9d05261708c5a80d701ac0a4416989a61a9a0a4cd3706de399c1c98e5a826b131c7f1406b80d60dbc699838f1a6904ce1b78ff28237203c1f6881481ef13fc061c69509d63aa2038cabf034d01ae1b7839d072e396202fc4eb11f9) (q (ReplayFast.packedGroup 6 0xc3e1998ae884170c3c105464189de3bcc213842a8c7b13bc21586ba8c6313bc2fec32d069e10d22fbc2570c4d10d621a8efc8b0f0ccc2c345f1814e22ba2f6c15102a61a541a783128b871a4c5f245c186b20c4a2dfc14f029a06be1068199035e34522a4c549003116f636488f28b430cfc37185088b330b241268bee8b0f16d4619425f8666097a0d4c2e9035115c636686dd129d15567c48500899710140ff41d7898a11c43c3401d8032200400e814103ad11fe11b8360803b006400e827d90021b5c417401d8ae21f9c14c801d0ae200640a287ef0d9a20d427583551dae09f436e882884fb171c2ec87f50622204200ec27d053215c423f801d00321554172863d0fce1ff440d881708d303d4265427d853215c4349847f003a0b1c00c81450b0e0b7413e8555008a164c0008eb30d9a1b743f787e3106a20a41ac87cf08d1165e38883d68b0f1454293829b0c8d11fe23f85718ae204f441145718dbe0a622b4c4d317b1155619f833b10d111fe14c801d058e1fbc3f3833f0dbe1b5c36686dd104620bc41a8829028213245ec85250fc611a640587f5057708dc14242b3867a0a1214dc47105650a6600c8800852f088410d8e0a803b00745218081100d04ae1b086df0ded017626a812a803b290c1c6801910021fbc02e801d03af1b7c411401d9486004c063851d03ae14542be814f003a054c0a0813d0fc61f9c14b810305360af41aa8104852f0a5c14c82cd05361ff214cc33f021e0a6414dc66102090a6618c851d029e149c3fe86650a4a1fd411b81e118de381c6d7836105361f2a14bc14f05821ff414b82370fea08bc2ec81058d9a20d202ec0130a3a0074293881b00ba04f408287e705761ff433482cd0ca203d46dd405d903611a41c6814d08fe208c02e83f110210a5e2aa8299052e36ba14cc29d0532381a2aace31053236ca294cddd1c5e07cc72b40198a5200641a788348a53050c36588228033050c00c86950a52154e36a86c1128d14a600c81430d261a54055c9530d96250a00cc00b02a2004c0a980190a960cb429483130002010c2c98ef7015515460ba8daa834b37240d28dfa8a9f08342a6cd23033a381a2a5c82f02861b54411454982a2054c1958c33185e0c4a2a3c5230a3a1aec35b83590bc10ace26282b28a87132447e85b31f2114a60898693066a3aca15dc51d029e149c0a982bb05820d54331452589d63f2a290c5a30a423b5c248849d1d860be42c8452185ea0c0476184950b21146e1028eec8a271974211450587de3d021fcc4f507f2378c51843f987ea0fe451441cb8462072c115450381ea0b2c32883430f65132e2328b00893f1a3c25d876287ff0ffc388442783d6109a229c4b9083d10d61cc86ba8857197432b80e8802b078c766822b1d620054101442389de1ada20dc3310d4d0ffe74d8f0287cf13ac26486bb07323b5a1becb971e0507fe25e80db06f907f60fe81ff06250f662ac862501d10a6614c82951c210a5e6d982971b510f4e60f83ce8733157c761858901e10dce030838486e316242b080e886df137442684fa86bf19a40df86628117162c04583ba801b0034614430d801a1d22182c00d1801037e00680de854f00345ef40f9801a03e2128c00d0aa5026e006809a84330034397420b801a1dda102c00d0a8d07460068fa0810f003404341cb801a407a054c00d0151071600684348387003415341bd801a3f7a0ddc00d1fd106d60068fdc813b003404e41a7801a3d620cac00d1e0105be00686a881e3003407840e9801a14a2010c00d004103460068a431529030e5f5876a816707c42a74073869e2e1a016c00d013e0942011c99d05a6266200dcc1514250056006853f203d00260048f48801b02cc03980b3001a1484289837101a213fc27e80c3002a3aa4349816f0046031430b801b079a1712011c00d0059005600a810d00462052061c00d018502ce00681950166034427f84fd01871cb406140b3816603a44134195832a20e4367882c832b02cc402418f89d61ada074c0e9034d03de1aa8ed6816703dc059882c826b13cc77e4133869e108a08eca1b023a06b40d881991c2d04760e8819b0369046e1a786b881ef050c1ff40b3828601ce41386cb037501ae18783728097012c30385f11d21012e74685f71d2900de1c8839f1a6500b6016803719be0f84601402d801a0dbc666804b1981008e006836f17a22cd40118cdc8053171430b401f9bc230dc623400d823a209c0a0801f005a003408e8827026a071426385930002030c0e580b2801b003400fc11d0995003600f884b023a209c016800d0bb222ac46e813d10da3c0c38f8713060a3de447887a10379003600f88f70d820034478401f803e00340e5401b81a213fc062801500863aa417e830f006a080a006c11d104e034427e84ff005a0054006801b0d263de475480ab0085007e00f806b038600b408e88271ef200a42ec80d10a36144c00a852500e62b4c320847d1e0a065407b82e905ca063c0ae860f0192076207bc0d101ee3fdc6384073838600b408e88270bb20dbc00a801b098a046c06180c101922edc5fc8c9d00e60f7447d401f80d6070c016811d104e3de42ec80d1003e0054006801b0266082c10284ff0192030c3748bb6841b370c6e681a31a11081636b888c83a3381c0cf8e2c80d70474413800d0036) (ReplayFast.packedGroup 6 0x151e0eb88250a4f1b64291c13f1005147636f88488a37133c13e44858db62542220c6db11d510fe46988ff11f231444814439827621ea20ec1d710ee0fb443841d78286075c40143ef86da0da429143e7868a0fba1c1c36d06d2107219dc383025d0c56545857c83af04f40eb831506da21bc19d86cd0dae21fc43d805f0f9e15a423082f9066a0cc435e8629127a20ec43385d501e207fc43a433b83ae1b7443c41d79026121421c81d708c2017c19d41d788720f9c28e84e506d20dac36688370a4a10fc40e81d711663c0c05787230dda1b5c1f489330b8e1af43e7443f89ca0db41b4836b0fee3c0c05787230e421bb43cc83e9087e171c325818e87cf12f4272811107ce1c7c78186dd0fee20ac292833a88730c5440643839df2110218ac33b062a05dc36b883086c70e0c3c2851a86771b3441b43158d9a20dc242851d06763de418a87f1101213041b5809907ae1c5c3be83c307d6204a19dc141067611841b68369103a20c43f2868f097e043c09e87e909c610e41b182490f2e192c21f452386c6376221cc33f09c610e407a87fe8a3b1b74415451b8baa063a28ac77f0f190cee36e882b0d9a145419d814110c50cee2748f051f960504423884306760b3436b88311ef204f441f883b063208dc1b087691d363c0c429451589d21b3436b883710623c147e58f790ffe1fdc3f8833b059a0aea1f7c0af07dd12ee1ac81be862b04f418a87e8893f1f3c43c44358c5e07fa20ec3630f2e11021e3c77d078d0c5621a841d02ee0c52247c335037d0fbe1b4836b09ca3b6c0984315906e0c541f784bd09090fbe20e8143086a1324280849d07de203440188190d9e1e9c2d9882a862b10740a1843507de2034348811106da0dac27387650e220c5441586cf10050c563e78543062a024c091848487df123c273869102220da41b588130b920fbc1f1878106c61304242448f886a139c348811106da0dac242882b09823de43b285970fe112160a087e4887304441b6836b091e1c9c097443590621b5c0a1880288570db41b4841f81ea11043ce87270a11084e328834301ea084a20ec11108c211d423b881d1032138c23487ff083e20c425d841c883f138c088836d06d210ac21f879707ce12e425e880d0fca0cd420f88370d921f3c415442b8c9619341248836883f0d540df441d86da0dac347862b1dfe1e7a1f3c36b06da127c41884c90f1e1064314862f08361fea1ccc41d090a107a0d2cb5f0dbe2d7c36a86cb170100fe01f81a486e30ed421c436386d60db43b14305859a0b2c4f042b7899e094214cc34f065a134c14c42a786b23ae200ac9e312ce036c50e40138026005208bc013022d0a66009843484fb004c2fe4251802618c2122c0130c7908360098640840b004c28d41d180260dc20e2c0130855070e0098398837f004c1f3402d802600b2006c013001906f6009866a8377004c18240df8026037a0dac013054d03e600980f8835b004c12841a9802608120d3c01303a10656009866282df004c0e241538026070a0a8c0130379053e00981ba829b004c0da409d80260272082c013034d03c6009819481d3004c0b7404f802603c2021c01301d1008600980208063013c7b4401d856e1a9a00cc9f5136208dc4e4401380260d7400c8153003a065c28e8515029e05440a6857f023a0bac1748571048a0cc40df84c91d8600c438240138026041400e81970192010c00c820d11d2054c28e8515029e05440a6857f0b7a06b408e4105820a053c0a6801d0e0a006410688e9032e05440d4829905d60cbc0df85bc820b006400e81970a3a14540a7814d0209083600c81530d2600740cb851d0a2a053c0a6854906c604162bf811c8033054c2c38019020a20020d6c2eb05d20cc40df41a18b9a0c2a082c6cd0dbe054c082883502ee208a082c1a102a6161c00c801d032e053c0a8814d035a047417582e90662186c01881bf020a054c2c38298835b00740cb851d0a2a15aa0d0c1530b0e007414c81a105ae08320d0c1530b0e0a640a7814d003a1c1400c819702a20bac1748331037e04120a9c54b04f902ae0d081ad1a0d007629181430fda00741958c330b2600042f68683029e05440a9814d015603242e1836303a902ae2a980aa8a471fb400e827d0666161c293814d02a2080c6198593029e032429181d88a4f15c433645238002148c275854d0a4e151a341c151029a3e3c00c46818662191a336c5bd11d1168618b85a08a4f147428a852702ee19a423a857c8a47091447486db11c5091636f85230a3a145429382448b7f02643de83d68353065c28e8515029e05342bf81a88a9b1a541aa8eb2886f1314336420d829e053410685bf0a9905860b084368cfb3d8c7e086b68cf718642c4861a84ab09547dc46798a7214dc351467189d613142c0866d88ee140208bc117013a1162332c6d10d8a285a12bc25715c21b5c57f42578d821b3456f401586a2078c11581870d260ccc00a809d022e2f3200ac3330d260d440f184591dd600520fec351060e095c0e54035806a07f2234c34308d10f1606d83c487b3045453342fd84721c0213dc15307b1082e180820a81170f24045406b85fa01aa094c27b025203b2092c3230249198e349889085530d441544655822e2ff212dc15304b5194e1ac8ba28873044421c400b80162eb2139c03504e5))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c11241d184c211047d781d708ce04d4196869303fe0da417781d1003a188419d80f3044b0b14112836d826a171c3fb82b710250cee0eb84dd06da0da419d41d18b12010c0e88557198d054e0eb84dd08ce10ac220834f026a0984196869303fe02ec25b810f07de1ffc65d86b3035219640e1851b02a6163c24c8df118a904d60ff844103ae0f9c1e383f5069e04d408d8245040a192c36d88791272112446743c788820f1c08d83e704c20cb477e8491009e10662ac8618878f075c220826118a21b2c48c861706d702ec0eb84b706d6164c2da83c687cf098422081d707ce0fd477e811b092213bc5d38faf036a164c2d486db03ae02ec488892107f622721fac3f5090a075a1fac6cb03ad0f9e28b851f04c2110462881510a4231547d78629092a133c2c881e707ce140c0eb43f183ae1b2c235893487cf075c36580bb03ae12dc1b68919126a228c20c8f4f07ad09860eb86d507e211042e482610ba23bf4277849107ea075c28a83e707da165c2d28e9684c3075c36a85c907ea11041f882610b8e176445c8439056f075c26c836906d60ada130c1ff08820fc41a782451276075c13084f907ea1364784820510f610ac468426183fe11041f8834f048a075c1fa84d9017612dc087836d06d6147429784fb0b8e1eac08d87650c961a3c130893a87e3075c1f886cb12a914760eb81ff08820d3c12286d50a2907fe22081d70a1a143c36a81ff10620f0619681ba83ff075c28181ff078214741f3c1d707ea136405d84b706da0da436586d512aa149c43d83e709f622e43d581791f961e5432584ef180e24ea293c1d70daa1b2c4aa84d9017612dc78485c70a5d14761e081ff0a1e143422080bb03ae12dc19685ad0a4e06ec7d78629029a1244365851d126a3bf448e85c70a471364297451d83ae1b2c22080bb096e0db41b4836b08321e343bf856b118e3bf446085c70a390f062e4844103fe02ec0eb84b706d61b2c36d89510b0e17b44cf8c550922164c77e83c10b8e1de43bf85228bdb143c2e4850d08820cb40dd81d70db624c40a6856b118517260eb86d50db6252a0ffc5c903fe075c36d89208b9307fc22083f50b8716b4293843f8a72186a1fac92507e31b540eb41ff83ae11041ae83f507da0fc42c381ff0b2e16bc36a843f0b7b15dc30d459783ae1b5448a41ff8a1e143422080bb06da0cb46288527037618a40a6890b03fe22f22c3c44103ae244436a894b065a134c2dc8ec28a4f16b462a444183ae11042c385970d961b5447a88ef11b613642938ed71e121ae429084ef10d6192c470846704c211241f688c911ae06a459685688a4f165c0eb84410d9623d446d86d511de02ec2ea85d10a4e133c078858b070e15a42c9889507f6235a293c1d70882165c2e388db0daa23bc46f852703ae136405d84b70ad614bc45d83ed06621f3c46b45978dbe075a2c5c4cf01e21a8a2c3c1d70dbe0bd40eb84410d961b5447a88ef06b60d6443588a903ae1f3c46b858707da236a2c3c3e711b5098605d81d7096e0db41b48261180d11260eb84d706da0da4224457f893a3c1a15bcf03015e0ada1e3c8a301320f5c1e387168ae30b6c5bc456b81760db421a4553899e1a9c35182f70b7216a40d482051e7a06b22a5c1790bb2197c32c81510c2d151e208876e832b1a5476b8ab905ea0654256858b1d85134612682cb17650fa62e88520817702ec0ebc1d710490ade76c83e88177134405d86cb0daa11ac23386df10c6218442a8859056e2122224c0f50a123be422444d181761344281452788d6237a268c0bb0a4e1b2c268451588ce24ea268c831106e119c268881c8a0711ac40c441f88ce11ac49640bb81761b2c05d850303ae04fc36688e48177140c20f81d70a8e14544a289371292075c26a825111ca02ec36e893e8177075c26a825111ca13bc19a836d0f9e22b42a98fcb0176226c16c8f05125e22d418c8629119a08dc20c82cd0f261db409545158a96140c2a386df0ad614542b884d189a209442a984408ad71b7c28185150dbe140c2a3856b0ae304fc477456b8a9613bc36f850306da135416c825116da18a422088df10d63f2c258841911521e3474d8f0311b5154e7d382d90b4603c42a6c5d50a25152e20f854b0dbe23822a5c13f0a05152626c83ed0a5d148e490836906d6147626c83e28a2b04fc47a450383ae216c28e81d710b6214c26c841f10b20db41b4836b0a46218c2778efd0a060d3c2e386bb0daa1b6c32e865710c221740a8832d0532146c352884f10aa18a41f684190a2a0f8a291c1d70d96216a281c1d710b612bc25a827d10c102ee0eb80bb125e12e448740bb896212cc48540b7817602dc01044418dbe110220fc7e503ae209420f84b3101a12d441881d7104a0f2c36d882a883f075c41284d706da0da41b5841f0c96301c3cb850310621a3c3b181110fd21b6409c88028a07148c41b81d7104a0da41b6841f0c96301c3ce875b0f2e1e3c5b68fa705b21fa4314861d083220643b387fb0db6140c41587ff0cbe0542291c1d7104a0da41b6841f0c96301c3cb84d706d61a4436887631006044409c87e8883f151c41881d7104a107c41b86d10a45107e0eb882509ae0db41b48b6d0fd215241aa841f0ffd152619a81d7104a1ae42e388130a5e075c41283f507da20ac3e7880c8a5f0da41b5852f07c5) (q (ReplayFast.packedGroup 6 0x78c04d8ad50e3202840b3848484670cb4767834d03c60e2c12f85b5046600e40e7861a83971f3457285930b7600042f986f5013a02f40e542338b6a2b9206ac23301aa1b6c4ec40d589060a942e180d4890708cc2e043f787ae0fdc3c142a584661b2c4ee423381aa08cc24384af090612cc25a84f7054a1ab42778efd04a21b142e38139154a0df45c742a581aa04fc11984b3096e1b2c540423381aa1b9411982a50b8613b636d8a30854b1b2c51a823381aa1b94276860504a2135415282330db604ec5324233854a181406a86e509da1b6c2e784ef069e1aec32e825109323bf4196869304663dc42c78c55062609dc09945cf89de3c1428d813b15522a6c2688a9c854b035430286e504a2135427682a50a931b6c4b942a581aa181427686e507f2137412884d509de146c15285cf0a9213ec3d6871307ae17be36d89c08b9f13bc1a786bb0cba195c12884990d420dac0f385ce854b137412884d509de146c2f782a50a9213ec3d68713177a0f5c4d745ef89de0d3c35d865d0cae094424c8efd1e0a146c196836b0bde3152302c62109db1b9406a84ed0b8713bc77e85c30c6113b606a813b0d96264c06a86e502761b2c38084ed0df62712276c4dd02760ae41f88a410c0a0fb427647018e223a6c30246e58dca17320fcc3d7013207e2132c3250b3e1a3c1eb80990e221c5c38d875f0e7e099237dc3d7027e25da372c0d50dca1be609d86f78daa2642374c3ed0f051b9606a85ed09de3bf42e3843d0dc71b5451f443d89ba10f2370c6d5138511be277846f1df90d1e1a3869117cd1b1625b84af14fe0944540446f88de18c22d8c5b10dc911be19585b1165e0b9c14bc5790c35085e23782971af6085c6bc46bd8ae6186231ecc490195181652089dd1e06264a237ce411c4a08546c3446b88de11ac50e45ef846617bc31e815d1b4d152623582a592da291c15289ba8a0b14144f345218c0a152226dc5b109b5037629087c6805f00bc06e46a9867a0cfc54942d987d20cc406f814d09261a942d68151038a1dba06ac6df01a9037e198814d0d4d035606a8a0b07da283206ac6df13961b7c06f866d1306282c16c8a1901aa283216cc983188a0b647d3853d0d522854359c10914191aa627783e9038a056450646a1958a0712345c33d12ee28d415d89c4896312cc2588a2a8d0b08dc4e040df8dbe037a341c1e7048919ce198863b0d49037e09b80df0cdb1b5450b40df81be19ae3658a1881bf259436d8f050eb23c2450a89f50cba195c2e881510b16283c26889e106620534352405d81be0172331c4ab0f4d19062778f050cf918f62e585e08c431b2c31046318ba217aa313c5d10085188636d8a5c8bff059c2f545fd8af2010a2fbc6db0daa296a2e7c06b0656173c1b345f58daa26a22f7c32b0bc61a541a7836704660b9c0f38aa28bdb1b543658a5e8bd70d3c12245cd8daa28ca2e5c1e70f4517261a5833a8b831b544ed42338bc6057c11945ab9d861a942678fda8b2f1344523459184e6080a103c537040d13e62488f5e881f3dc4207449f89de1ee2207c49f0bc10e9620884f884ab0e8c12a419f9da6067a12ac3a5081d03ee07d8254833f319c0cf44f98cb617da0cfc1db09f2075201fc03f1ba638340cf8e428b0f143461e456b8bd6152474485f51d1d15262f785ff1d1514be104853f0405149e36a8b4a87430e8469a4159876a02bc0ac45218dbe1482291cb4916e229ec2688b568a431b6c36a8b7c8a3b1b2c36d8b7e8a2b13bc7e5409b89de16ac2dd809b038a3bca26fc49309bd108e0e28422801b134c006450b835a0832282c9fb09a228da281c4b7096229da27cc53b0af9136e2bc8614893f079c10444958d2a078c2e0425984b23ee2242c09b010d11062c6808e860b110418289f488830c142204101820203ec010444982ba1c62220c2d313bd10e65b98b4b0c562d12215c62b141d107e2bd86f8883b093c162427f9cd209fc72c43f58822189a077c00701de01721f8c46b14950fbe2358a3680e73d8c7e0807287cf022c25643c78d96294a1d9c1a902f10e0e13c8a4c86db05bc30b406380c608aa131c73d062e0cf40f0826317d50dae2dd85ab00850ad615a862517410da618f812286bf3c0c5b340bb89ba0d7a001c00301750d7e26c8aa686771a5c77540bb8176142a001c0bb00050bbe74d8f0314710ade1d983d084c316dc1e742258dea0d7a107c4b7150907fe26a82b083af1c7c39086e70eae083a084c4e50b9602bc7818ed90a09035626d83ed076a3c0c05785cd1e3d018e06a8063021107462a3804282a713bc17a82fb1dae3f94122413589de102c26786930d463b0c31c82f505f609147e98ed68177075c36581350b8e098422080bb096e054c1fa8c5112320dac7d784cf07e215244944153888204ec0a98441069e075c36d81350b8e098419681ff017612dc43c849f0baa174443783c1048a21c420e841f0a45054e220834f03ae1b6c09a85c703fe054c12285d10bb6248415b88b682a7075c26e86db026a171c1308441017612dc0a9893918a217542e8890d0782247c1f6841f0a5d054e0eb84dd0db604d42e384670856054c325867303a2233c46585d9056e229a0e8c13504c211041a786bb0922267c25081d708ce1374196869303fe02ec25b810f03a20e0c0798225003a06b41b64225826a) (ReplayFast.packedGroup 6 0xd0c0b287110e2e296474d87d90efa139c3278a3b155e1ac41da83df0785077e07c8a2f03be26fc52b859f027e25c404c862d0e35077e07c813b131a05ec07c8087137e28bc088831d04ba0d3409f897101320f5c38887170e2a1bbc74d87d90e7e1d3c0ef8a01095e2d741268a590d22139c557864f05e602b45d486b083bf0cb47678693063a11541a98a59134a2abc3378157015a0aa40ef81fb0b2631547d78629099e0bc4138417b81f219cc4eb89bf01f228bc0bd8a57064a167c13289ed03f20a863608a5883f30ca40f0813f165e25c417081f9046a2692132c9bf068a04440f082650ca905ee4eb80f9145e021c0bd89ed0ece29140d58a0108d229342e18a590443193c3818a3a82f7275c1a2811102f6280416581c1049a29342e18a590c9e139c1a387dd0e3e1d543588aaf04420a820bdc31d065a07841a989a5046a055c32a812b81321f5c1eb40c3867a0b2412680c303d904162608099024a0a1207cca2f010e284c0958a1301f2041410e8b76820b284c07c898d020a28045bb81658a2a05ec526410581f20514509833509aa0c345bb40f9942604ac509810502ca26fc07c8b7682cb284c09589d7142608dc082833d02ca1ed4142813712e1059611b833d026e25c414286cd05a6296427889ec820b284c4c68105137e04ac2da833300890416509810502571b5c52b410593ae284c11b83190d9a296408287b502561da4084ce9b1e0628ea082c0ef12e228ec1ff83d6810f0c3c09d81050c0a0c3c517898d097625c452a8a3b0212275c18489bf0d9229640438a4d02ca28040bdc1c108d227b43b38a4482cb05ec0f1832d0d26004c05e810d018a0ab42e4852f02c90c26260859b01320f5c70183088be711a452644bb827e0c3e082826d942605ce36e8a54820b050c302810504da285418789c1146213240b989d9046e0cf40a089730b7e0a142c982d31d860cc44f74173938228c425d835905f20cc419a8a3d0e7627bc4b9843b0c960b4c3888e9b0ea617cc19f84e5185a04c44d380ad038e08ac5018173049a30222c7c23703410c3e35e826d8dba282c4d9859b0282259426083d701321c5c3be83091419080e2608c34820b181435682030c92285436189a7142a276411d84eb020a19f450182e91511080e35686050c9228c40a08a1513b21b0c4b984c1142a0ccc26486a70c52041450182cd061e263c0df830112e6080c38f858e84070c6c389874d186a024c755820313de055413646498c921b7450546c59e0628a2361c6cd14b91ab6302833309761ab435eca5d0d671b3450a46ad8c0a0ccc25d864914161b3c51a46ab8116032a33ac965141e036c4f046498cea1a82011c02305aa19222e7c5cf1395001600280c08d431b743648a188ceb1814264830f066612ec35086dd0ce91a8636e89ca8ceb1acc4c1467382762632302c60514ae1b4c52a4655827e25c2302c1430baf175c36b86d3142917ce09e898e8baf285c36e8a5a8b9f0b4c4e3458f9e0628f2296c13d1321148e09e89828227044c36186cf142d044e50a86c714b503be7d385ad115a13541f4833502261a541aa84f7061a03ba28ec6df16c902363ac808d0cd113de1f480df06f314341bc44f187d23c243ac85d506f719640d481510ce50de62ea820480070de41bd800288ff3a740f6c319067a11fa0b2c1ad023503e678485d50ba21d642da838b01f2162c30e843f0c8d023678485d1043a1d641ad81150d2a1874312838b062607b4046816481df08142ea86550376054419d873901de07b2276c6d5155512be099832d07d23f2c2ec817909220b9c02785750c31124e5d386f30051121e1f6852c88af1b545ba4455865a3f2c248830c88531b545ca430d87d20ecc2d68ec2856b2e9c626417196c206a2031c35b00c6052a0b2c6750295045e19481070012093c16d8353175d03e61c583e90eb23c242af814c813b1a541ac87cd03c60cbc0b88f610172045c04e81650619039e1c582b107d2053424885d51df903860f1832b069e1a542ec82a715721ae415a8494816f039c07080f9016e052a1f8c55f04490dae18c8317161103fe1f68b6681ab03fc27680ff01aa145409ac6cb146903fe1b580d5090e0fc41ab80bf09e204dc07f84f5013603743ac8f09010e195c22a8457035a1b6c09a8429092619cc2c984af07f61b7c53d44af8dbe2da2249c6df0a4510a636f8b10826b133c2148134890f04ec1b543f181aa0dac09d85150d960fc2241c6df13050dae1b580d507de145422dc6db131d0fbe365899286eb0fb44c3436b89060dac1ba83e38db61b7c50a437587f2035427784dd096617dc7828ab5027e021c128851b0b8e124c24387110e263a6c3bf87ad09f611841f783b507c60dd422d80f3025e0d0c36d8a02890f1b6c21d448592ba26c44d784d11375120e06a851506d71b2c310836b07e31b7c50c436b81aa0dac26e84b3027e25dc24189c507ae1c4c3d684fb0bda0fc461f84cf04be3ebc2d183c0890708cc2f6443b93820f5c4b9436b87da2902152c2e11d9d03f62eb80fc84bf175c35e4167831608ba0b0c17f0876071a050c4d51f4e015406f408786b213bc7e285db048a1aec32b85dd0d26078c199808706d605845ed409b8dbe1472043c33306b2078c3e6809b0932000422c859301421c64355808702ce18d40d6409b86b2))) (q (ReplayFast.packedGroup 6 0x5cc01d89ed142626342698251149a0704500403b93da000c110803b065a0d4c5f9898d09a63ebc2d485b9040a0cb41a98251040e2694118824102ae287c13142218006134c0b9823d04da04fc19682511f5e0d4c11085a90b7229a45f98231040a3c74120815704c711ec5dd423d954204fc53142318462154c2d485b90c6606b4102423986622daa0ddc3c50de206ea118c5310aa6162c31c85dd040907ee168809303f508363898c4b023e1224131400d801a16a42dc850b038a18d42a3400d89a630ec298800d0c761774106422194de0bf4541406f871a01ba10dc5b90019081e4eb82fd1475070e0e186ba82c30d440b042039f0e0b120ffc43f048907ee11f825d06fe3d0c6a941f98bb205e40fbc41907d205e47e58491009d07963668b1a818708ec061417b87d2162c07885ad02f605420efc47f1e0506fe2a682d882170fa427b810b0cbe0dea061c31b018506ee18f8268836b07dc7a783c4821b043475e81f6821b036c31785988027078c19983590026031405e810d0a5e3ac419d81ad036a3bb20d0c1c50a8d05ee0d48d4c82b3101423284348213193c4ff40f981f21a1450a40f9847a08e44d94097866206fa043c5590c25000e04381430005021e0018087012e03e40848f79142e149409241098a4a3de409840f98006021c04b80f914163de436b8a3281f3000c043809701f2042450c8f7902f5042629184eb1ef2285c0a08965064e12fc4e58109133a283478180af0e3e1c4c3e98181012605644fa82e90cfa05d41678a891aee385406383bf07d62b0c70c869f141214dc2b9867108550566275835504923b5c0d386590cbe174430d8207008504262758f79142e05044b28327097e28341da84e51e0602bc38f87d3021227d40dd8a0907d60df40ac84150b8e284426d81a10c2d06ee2758bd5086e164c507862b0d3d0426275835504923b5c0d386590cbe17442fe861a81f3000c043809701f23de408486d70a5904267bc81410dae0cfc4ed897513520b5c18d823b06c204243b440f98d9a03e20b2c1a9049103e636b8f7914be14b47bc814112ea276c07c812d09d63de44ed8a3f076a3c0c27280af0e3e1c8c38986ed02ca28941f5837d02b20f942e3837709b6185c52881a18b4e07120b2cf79028225d40408437019629245de89f11d56107c0f2850681f3024c0b28202812f000c04380f9012d04c6366813081fb18d40a840f981f2149451a86cd141503e629280fd1366286407c817b8d82285a07cc4c9027a260c2928a19028225941eb87110e2a3a6c3ec8791155e02b40d089e101f22844274829b0a02283c23080db0c5e114a07cc4e7069219340e083c50d6227d450785c706a2185c11782310b46062407c40fd81fa14940bd40fd82821b3429280fd02631b5c52f40fd8a4a25dc1eb87111d3604f44c9833f099229042728131015a068407e89f283430cc43538ec30c7618d40b781510c32157411740fd87ae1c4474d813d0a4a264c19f84c91482139409880ad0e2a1e441698c2d135603f452984e905361404525846101b618bc1cc40fd81fa0f142848a4b140e3f5c0e385d301f30be40dd4097800603e404b41258d82286207cc13d01f21b5c50540f9828203e436b89ca81f31b5c4d981f91305025e001813d012d030e5de82d11d59025e0018087018628cc50589b7139e1aa44c28319046e025c51a81a11451025e505809713f20b341b087691d361b12061c0c3024a086c264814103be08840ff81fb06623b0c2c980f90b7e05ea110c9e10d9a27ca092c0c30249086e50b86cd14bd04960a0812503bf260c3668992824b09740ef85cf068a049416989b312ca28641eb84e70e223a6c3ec8aaf0cee086c358412585a626cc4b28a190132078426086910249077e0ef81ff93961b344ee41df83be07ee4d981f992ca0f5c3888e9b1e0628320efc6cd0d1505ee36689c481f31b344bb40c38282030c07c89c313b626444ba83d702cb1c44084ce9b1e0628fa07cc141012e04244c1897b12fa260411b82cd01f1042604b83e90992050408480df0baa10640c7410993c226bc4e38961060a0422061c1410186285c4e189db132225d41698109867e0aea061c25d0282025c18280c3130625ec4be823701f1030e12e82e5060a04440618109068609740e084d102ca0a6c24289d30576283a0b2ca11137a0aec4ea410993ea0cfc00c89f5050a26c2061c96512ba257c4b1823718de030a07cc98312f62564159897c812f0fa426482490cb2197c0d48151012b19e430d4003810e03e40b280030466295c15080858a2a0382001c0f90276275c517810914ae12fc07c808702ca000c4f682a1131a06ac500832b165e04fc16382e1147625c44d28f03064e05d438f87210e261d5c09180930b6202143188e98810b280452687710109000e4eb898d04ba000c50081c1149a11bc15040038c5a0a8408884bf0d1e2084782813f149a28ec4b884e3076a3c0c057871f0e461c4c3e987630dda0da419084070812025c04a83bf0b3a165400183e48213275c07c808702ca04ec4c6810913da039c0d58a5904422802084c2b9148a07fc4b88bbd02121c420b2c0f9145e021c4df817b03be27b40b28a5703562804339813f12e20f5c38886c11d3629642848515149905963b3813b027e06ac522898d12e2280425c809907ae) (q (ReplayFast.packedGroup 6 0x1b540c88a5080c7270c0318974807f17dc12e80e7007e15c41f1403f807e188406a876704f2002c12e80e7014a028403a82b4814b02dc22d84dd07f213ec3d687130db6079a04dc33f068627d202ec98512b20f5c4bd403f84ba039c01f85f70ece035c13c403f8bee097407383311dee134c2d480df012200fc09f80a5013601742ee80bd02cd00fe26983310d4e18d405c84f50ece120477b85a901be002c12e80e7028a0d3415283670ae2160c140862105de1774329803e817302e43b385f6817317dc08b825d01ce024403d80c9001613d402e80b8822f0974073809109ea045c09f80a501ba017405e80ca822f17dc12e80e709ea002c05cc1450296045c05c86208297097407380d7801a188205cc34d06520d9c26986a704fa05c431a827705060a0424d81ad01ae052c016803d812207ec06580bd007a0082048c1e901720ee404f8090829702f40a540bb89ae02ea0b8c50d0a1e086a0b7ce970bbd052e77a822f0316082a05fc66514321b6452f40b7896e12cc4b4400b84ba039c005821d0509018e19184b70241002e12e80e700160a941f1400b826e097407380bf05e609740738f090bba176c3ac8695027605bc218835709ea052c0318f7f1da20f6411582f903d202dc5d7800b01b902de18380b702e10c1e3798b270cd10bce09d809a80c70c1c127806282df04ec0b742a586520a920b7c16f01aa1b7c508416f84ba039c1f180bf09ea069419885b3167e18ec31a816f084e08bc30a855d02990ade365897681cf0adc046826901fe039c2f6876707de06ac178c6cb149611a450340e786520d3c1788149035604fc5388b2f058e039c3b386f70daa28fc4d48a051e0605d407a86510e19039e21884f508f609e417980e70daa064652484691409039e1a2843104f213d423d81070292135c62880e714fa0644184899b046a26c2184c0f508d20dbc51b83ed145506460888c7f1b6203d44fe89fb13f210140c88f0285e705244c089790dee05d40738e0d046a25ea178c5f70ece06ac22d86db140611a452342ef8db6269a170c6d514090b6e07a899a85b312d425b8974857717542c042b78dbe0f8c07f808d1306042e36a86cb142e28643b3810b141e11a44fa4225930614244fa40ff81fe089415b82bb05a2039c1e342bb856e089407f8269011a0aec168c6d514a10b1636a8a8485773144516898b137a04fc4b783d705de1c4215bc22505331b6c527422581fe0a6411280d518a217b2112c0d518a20ca434a834f09de052477e8b2f0576190431885af0b7a186c29d83cf0192089427a846b0902308c2fa42258cc6089214cc62101aa13bc14c85f681ff1b7c15b84b3058a09a40468a9f09ba1b545ba8767182a0d7c74d87ab01fe13ea15bc2c5056e1472162c0d5056f0adc1f142bb865e3ca405385b103c90ade36f89410cd90ace2f385570c3507d6781871f0e2607d4185420f896a083a154c46305510ab61a182a981ea0dba134c9c7011a09a44be86d50db61b2c4ed89d913ba1d9c08585c313a6272423489d48543090c4d642698dbe272a046c13b011908e636a89f0811b1b7c04689e082bf1b2c4f9408d850a1b7c09d8a0d04720cbc134808d02bd09a606a826104d108e626c813b026e259425b89b305422844233823904c6282a11cc4f504710a8609d84f501aa08e611c808d811a19b211cc23901b90a5e25184a4844b13345b1840b0c7e1ccc13a842e83cf10ec518415f86b60454784875902be157c0f38224850b1b7c09d866a84db12a45ac40958eb2134c2b480870b66187404a864684d3029c19787591e12157c20742658b5e186a131c6e907ad09860538260847b09341a08beb07a9069610e81a48443197c32c814f079d05ae6f0816b079d08360038d3684130bdc3e14007800e0e84734400787360e7469c4005800e00120fdc07f00f600820dacac50b6a06d41c541e586021a0a0e1c55f008505ee24c84a103862ae2068c0c5041100ee01d817d0005013602180d1173d00ee01d804d066205ea046c10b06623c240df85d5011906d630b863502dd021e2d983e90f9e162c17a85d5010e1ae20d4c4cf0d4618e4319836c825b12f40da83c5080a024c3c682b70ec9013601d812d13da284c0f281a9009a00ec4b88a01000616cc2688a4516ee0fa43ac8f090abe162a0f2c145035300ec19a817b8f9e000a026c03b009a04b66288002809b284c01d804d0a96079401d804d0a962f5c09682eb0076000c4d285b303f60f3a026c04d142504161f4837902f5030e11f8237158d01363668221041a04b417587a5020a00ec1f4837902f6030c3ac865902a206a4782804c81872c1c5818ab714d62c5c19e80c2809b27b423d861b01da15dc6d6846d06fe01346c94221828a0836096803b01de04dc36687a5167a2c6c1108aac83db00b41e7412d94261b3401d823d14b1041659e8b1b03c22dec11b833d06d62d4c01d812d155a07b409b8c6b18de1dac5438105041a2e44120c0930b660f3a11ec3e901de0de40a287590cb206a40a88296825b00ec096814501de2cf458d822196f6077c5cc403b80762952103cacf049a2b5a102c0db0c5e3d4c1e2403b807604ec13641738c5e036c5de8ebd04e100ee01d86c914b100ee4c6803b04da05cc3b380031402291426982510be505ce01d826d05b604ca01dc9bf0006) (ReplayFast.packedGroup 6 0x6c009807118a204cc039c0d5078d01c62f685f5002601c478282d080e3006c02e808d0a2a035474c80730c6216bc1e780c900e1023600982d080bb097402e82e70c423c14042c013053101d62c985aa80bb097400d805d01aa0b9c6288f050bd9017600983c70036097434a834f00ba05e42ec8ab905ce052c32c82ab06ca086430b85370c31017600d813f04ba004c173814b0276018c6288261058a083c02e831f00ea02140468f030e3e1c4c0918093028a268a046c0130851021600984ec8057031c015407580261b5458c4063803602ec00984f5145a275451c898b0daa07a4528838307d20f0202ec0130daa2cea00dc6df003619aa00ec5b90b52071200dc3e30dbe004c02e801d00c614540df808d04d22d0c54c8f030e3e1c4c00d808702fa0f2c2d98b0514e6140c23983ce80c72d1c07f821d036a25043b381e301ca2c345b28c1516ce021453c405d802602841f4805d00361f3c2b485b305ea07fa02ec01b010e02541e58b6f153e29e45de84d10e222d5474d854b01c1007605f84570a2a03fa00dc0d51421004e00e86210db6004c00e800b13dd004e36d806300ba09741ac801d0862006c03a832d0266133c28d86a71d86004c24e853d0c6606b408d8fab045a08bc0f580c52021006e00d801d01330564523401b803a006c2a44085896e098a031c063003a1882031c0e7003a018c36d801d00ba01d4218813b003615244c780cd096e135c4ec8159148e146c24e8a3d03d23c0c518871f02fa1c4c78384730bdd01d600e85f680c71b6c4f7405d8db61b7c50a801d8132007402e832d001607e40af801b01320174628801d065a07e415b8233026a135c365846702b227140778a4b144e133c12f86a71d8618cc0a8405d803a026402e80850bd9017600e801b00ba17b409b86e1029605e42ec86e30cb2185c2c9814f07f6068202ec5ed003a087437b812b0073002c11c401d8132006c21880e7003a0cac09d805d07160ae4314804906a600e40af843104f21b2c4bb84cb149500e601c81ba80930ae402480b880bb026400e82610df201742f681a10dc6170421e85c70136046a02ec0e70221007607380990036135c0a6832d18a204ec02e835317e6018c134801d13ca119c0f489e680c7314403181350d9626ac4bb89c5022e2772031cc5109ae10c427a810504f211ec03a80b700c6257c0ac89d280c7018c05240b792b605644d040a5936e07a44dc407592b205644c4405d8132053409d8c51003602dc233805d014a01d40e08166829b08e404c81110bda0d2c371801b026e1b8409d86f705b21704781871f0e262ef41b483d70126068436a8a49044215fc35d414583c2065c0ab8235031605ac05782231aca0f6c7d28dd0826f1b544ba411182221bdc11c812b83820b8202ec4d700ba13ea08bc157046a0784095411182760262052c9e707da279203ac0a513f101763d587ad1d361c4c03a805c81331b7c04c866a81df12dc1fb40bf8dbe149a05ec14f0c2d026604c801b1a85026636f8695003610c44b280a107d202f408284cf0ece021c1c3830505ca282c4d989830132045427987591e121bcc2ea8a0d037a079c6e38d54817b13d405e821d028902f650781590039026e0d38616803704fc1f1813f0dbe075c0e5809b0796006c50c89cb1416283425981e706e1026e00d81370179006e0eb84d5070e072c5b6801b020a1d9c24186df13c202fc4e5401b83ae0f2c0e584d701de039c102809b0036045c08889e913ce07ec4f2411782e205344e482a913a5044618b811116da10c407781070796082c07a82c9049a1684284811705ca307210dc5d50c31082e26b89f913f607ec4fe401b886205c427a8a0d003627d40f382ac840b075c5b6848283f7118c0f441f793b628fc18889c283d312cc24341e787da282a0e5c1cb03ae078c09f83e283c70cd40fc41d7827e02820e5c6df027e19aa03ac50900e901261a7832d056216d41c584910b56012205fc9b3017e27d20b3c375130905364e783ed13a10076073808d12fd004e00983590666078c0b38ec30d4e125400e85bb04b6194c1534039866616d41f483870d4a185c30d84910a7217542bd814d008600e430e83010d7506ee19985b50d4a186c30b85390575069618f820481bb069406e412b864604aa0d0c5cd000506562d785bc812b250404a41918a2206820c5c26117a505ee235846c82e312c4001416785f605ea0a5c51706f1039e12e80e681ff097407f41178682075a085c1950d6d007634b801c821314f432140e589ae137454f40bf822203d405f40e186be2ca206fc5651f4902fe1a0824d09ae0b2c2338651047a0a8c2468442813b093416581ba80c708d40ab8dd280170974005403f895609b2005c0e7001600fc1f1809d036a02fa01fc063007e17b42fb80d501c1035e0848a5280c72de41a6832f03c61a4c0e5403f865e078c1a68b79014e11642c8400b84ba039c01f800b02f2176403180d501ae028424b849281af0974073803f001605e42ec833103ed02f64c986d11305002e01f806301aa002c2f683ef0dbe1d9c1e380b90356042a05cc3c705e20fba052c3ed13f501d64fc896307ae26c2031c03f0016097407389410bda1bdc28a8fcb02f2126c24880a1092e01d439b85591dc210bc06c80e50daa28145288c0500c5028636f866c80eb)))) (q (q (ReplayFast.packedGroup 6 0x3607c8a3d131e026410981c7142a03bc001801302e605f44e08f0514060b340ef89d906b2021455a80710bb60034247801d0b1627bc2cb89728133263c51e81c7149e084c00981730132280c23481c10376291a04cc00301de071c0b9817d138213ac50a835501ee123c04b85c712e627bc188809904622762109c6b3038f050c07740f9827a03ba06ec0f901ba272a0d4c21313e905ce52d86d7142903ee4a081248027004c4c9813d01f5004e0018013138a05f40b94013802605ce142812480270a1450c80fb00060a2c4ee8a4109ca05044bb829714ba16cc4a087cf13e60be40d48a4b177a13440b98711140e26ac74d8013038d0a5e14286dd14310a2e1428a1900060a2c4a089f305a6077c520428b94ba0bf45204285828603ea141c6cf141909fe17a8f8284fb1b3c4e5413187b60f746c041258262049207ec0fd039509e60b285d101ed09de10c858684e30ef40014127824e2ec2136cb110d9a2c72134c2031421035e79f80d681131ccc04483d081a7306414580d30edd006e209801a838718740e142658b72150435142638c5210b4031425f87e23b5a12dce1f1c7206646f24133871a04ca00ac3f3002909461f58014848f0e7400a4241872e005211fc395002908f61c9801484770e4400a4239871e005211bc39f002908ce1cd8014845b15bc00a422b8ada005200dc4ef0035079e7e281e68323147c0c841cb839600ea042c4ef0109025e04b803a825b043c09641bd80ea06f2111c6cd0dae2e4a09bc6cd0dae2e72061c23f047626b205cc0c3026e08ec05c40eb800a004407542159d861a04351405183e614cc10a82470e8e1d143df85e500a1088614a806c843b1bfc17240dd81f20a8203ec037043e186203cc557099219e427e84770afa183c351858b08423f9202bc07d00f20082004c0570011030617481b70439005e06e80148023005c00880c0800f001c1d88014843b087430486071c550876729860d1c59083e064803684070ddc00a41518b5e083c0a740bb85ce03b43228151040602ec6ca420f80ea0a7a092c125142d08360bd84810c8a03b40a880bb1b3506de0db811f85ae0b3c4fa40e1941a1b3452040dd9c9234bc1c98e4681b704f401d813b01b900de1d7803700290236223848b0889021e1108248802b021c00a8a08810f050c07040158dba1b34513808704560874046835d041e05dc0a0847d12ce3c1418d89f706c21dac3898a23037e088c00a83d7023e090406d40878456083451180870005083e19e820e843b0874115420f841e023419f813d152108ae36b8a24843b08741078223046e2732111c08d1ef226d210ec20f166608dc589821982fa000a107c6dd011a08342928a22841b1b34513416b8b6e186a046c03b0dae023206dcb4d177a2e1205fc4e90aa902ee073811701b604aa05bcaf115ea2b045598adb0b1e2a32056c7d5007502862b5816b0c0e1804722400b815a02ec050800b016e1d0c05f406180c21ec2105c0d9052d020e0a1808302eb06840ff408383fe05d4041865f0cb2176405e8002840f14dc30b420582ea07fa101c11705aa03320ffc03b01c9020e0a1803b010603920bcc4c90075020e0d0817902e90026004808283f70d4410141f98aea17f20f5c6b7007107a636e86d3142d079e07b867c83c702bc536403783c600dc13f41e384fe34e41c98e5c83af0e047de818e83a323f400141cb8992106a0ddc76713dd05be76a816e836b050c0da82cb01fd06d61638b2f0652050c08b416382c607420d3c14f03d901b6036870f1ef9062e6078f5082d714842b585fb0c163a4a026c04d02d504be272812e809b00ec072804d02eb1b4c077404d800609840a2803b01ca055c08d813f01ce2aec3888e9b02ea13e41e786170c36032402680ff0a12044436080fb0a2a062a026c03b01ca04fc0738abb0e2a1d3c0d58117069618b4360827101f6033435d85d10af20b7c32c804c82eb3a6c0ba81a18d8203ea0c5c1351e0602520bac0030b4a16bc2f5809502223c0c2848135076603fa0b8c6d7023505ae0a581678276057e08d815780761b5c072402f882e00ba005c00b040d030e00580c28077002c01d40038016000a0a8c00b169d053600587708297002c4c64145801626fa09bc00b160504d600589d68267002c200412b8016291208dc00b1425045e00589ec8223002c52640ff8016280207dc00b14b103be0058a5481cf002c4b840e58016295a070c00b144103560058b0e819b002c4d240bf80162bea05dc00b158d02e60058ab6816f002c54740ad80162b5a052c00b15b902860058af68137002c5954095801628ea046c00b1715012607680fb08f900e602480388037198400d40858cba22c203ac6970d32010a039c17501ea36a2038c3590e75001e10680071ce60e7c733406380c62be43168acc80c718ac3178ad080931b5c36986c116fd00e601c86c90d9a2df201ccb810dba2e9200dc10108b9004e05685448017002c310801b002600e412884d301a900e60058084802717dc005c01b0026002c01c8c5100e500e62f6800b803600e4009800b027e01c4046832d18a204ec1a98a2d03f201244de896f14720fec03a806280e33a6406a863100bb15e413240398026006c005805d0072314406a89ea807300e402ec0710c42025402e8133003502562fb807180ba) (q (ReplayFast.packedGroup 6 0x8f472d415982be08cc0ac415f9cd208e472e4159819a08fc72c4119803a04647574157813a036a066ce671cb608ec739400b819a002a0aacec50015021e043800a829b09e4005414584c6002a03cc0790015050e7c5800a8283059400540bf817e002a09ec1d7001504d60c7800a82530d8c0054115886e002a089c73b00150426292800a80bf017c00540ff8a86002a074c17700150106020800a81bb316400540db91fa002a06bc24900150306176800a815703a400540a18ea2002a04ec4e90015025e238800a812311dc005408588ea002a038c4c500150156275800a80971404005403589fe002a00ec4c70015005600a800c803709dc02a4015803608ac005804b03de000c058814309d6006c01a85e90dba283400a8e3d01ba175c301807111fa3a241c0801d04d23a0a025c00b0286012c36e89b28097002c0a185e90432175a00dc00b0006006c0a1809d11f9006e00581430d42002c23b84750286050401a85e9003603041aa86dd12ca2844507815913c2025c2eb401b801613f423b84750286006c01a8003098e17a404081d903b6012c05085d71d8a1a8c13282e51b4e070c124404b83b6076429f807b043a012a03dc00b01ee16240b2404b83b607641728145050205a459c8183174e1ada00dc00b0096006c23a8f9f010a01ec00580030bd2175c36485b90b520594009407b800600d410783ce8097002c00d84751f3e00d404280c1010200da010c4fd0015006e005803501b6020403d801b004206340c98567189a03fc27480d700950086005801b01b601ec040802101560ff427586be8043002c01a801b02860624350849f0ccd006e00580db00f6020403f80350006131c2f485631dde2214048802102de006c33340ff83a2002a06dc035000d03661128a1081631b2400940358016050c01a809d89d61a8201ac00b006a0742029c557010500f614d800a806b002c07f803502863f1c3504035801617a400180ff01b6155c0298083075211dc23a80d9010a0d642ed809d01963c5c1e78141044e08a429b8a1f00e206b40b281c304f6041c189803d02aa073c01a8b3903960c140588109048638a2084c085060a25944c18a11022a069450740b1937a26ec4ae8159135d00f60ea8129016200f204ec00b01fe17a4001855701b2176c27584c7013a164c1e4853700e200040de409d8016000c07f85e90aae03642ed8083098e01c404e87d50cf2070a04ec00b08ea027207fc109000617a407f4109801604242f481128237050c0054113815613ac05d41098016000c2638143015613ac0848475031e03dc2ac86690c46042c0f44109801602ac0a1817703d103fe00584c70aae210474b85e081b3002c263855702dd02ae0058013028604f40558283000617a4367898305fa044c0be89b28157002c0a1827c814b04f4005409b8282002a04ac05b0f6102261c280368107160c09c857c8017002c10240738106373c039854e810706bc0dc80aa80e7066c0d98d12809b0164777403b823a2efc60b400b8006020c07f817302ea055c005811b00ba18c4039400b811205cc0ba85d90106055c7b18261001604d4171809b0149002e0ba834f02e617640418f63011206d400584ef00761aea005c2e7026a059c005814d020e154201dc08902ea025401d840b0cae042425280d9009902260b981750ba2176404a8695032a057c1a78c5b034217ac205863f000613342d784a501121e9c2558274834301cc0af419582ae046c0b981750ba2000c03985ff0be105ee23c872b0c3505ce0ff81a102ae05cc08d409b81362a220b9ce9900e505c615986168107020c0af414b8aea086a0a4c247047234ca095c58302721612084cbb50212186a066c4c707521404064849d0ea102ee05d858302720d642c281730d6d02ee18a81390b05013e1f4804e811b3be4046409582be02140ff815f017613bc0b3834f1f960ca40a486bb06ce192c16380cd02e205ec095814b012a04d4315822d1e061bac346417189de3bf4318813f832a000a05dc69b02e204fc277834f0d763c1410680bb0af6020401b8451000d05ce2ab8df4826f04dc735414585f60be417a81d904e6076a09dce671a6a090472c41398a6e14e42bc82050faa04ec36986dd027104ee2bc800c8273050c50b41379cbe08f469d40618c32018401b412394ea078c5304121851e107208bce491a5e08dc7264115968211a45a240e781ce39ba088c2471ce9043e28c850d00aa085207ccfdb1ea103be1118251026d039e731823d1a7d035633a80ed0872365205cc25f0d75026e05c809b01aa08d405240e58af2077204ec08503d1026636b8990810b050c039c205010603fc04c80e5010a051408880ef026a06841a7809d022e05240668a71046a04ec0a5810700e5027634a8085028a078404180ff01320394192868f012a0444001825d049a18b416587430296045409c84f30eb23c2407386f31c7e1754087809d0cd22f7409586230e961334256820b04dd03be04180ff010a051404c80e5064a044400181a101b63f2c0a5849d08d2142409f812b0e3e039c38984c31786048a041c09901ca021404a8083035604fc09d814b068a039c261810f028a078408b83250d1e000c781871f0e261f4c37381230242024c133869f0b260f3a041c083026902660018c510409021600182610409) (ReplayFast.packedGroup 6 0x6f419b8625007d010e052801102360424021857b0102018403f80a3043a3b2401b40a38022010c04080610af600140a580fd00aa0214230811b02121a5401a86190b8e164c00080a3011612b420180b513221b5c4c140b5816a02e636b81f6816b06a4508407f810215ec0848255006d018602a814d05ba039202cc6d71e35010e09f804280a3035c08982e91871010e00285930002015404d8011010a046c34a814d05d201442e885d50c1e010c129807f02260bd402c861f016a0184065803507cd02d604280c900aa042433e811b05d206dc08380051b6a000c2db83d3016901fe02885d10baa010c129800501fa183c02a8109029a19f408d82e9036e004404281070b26000435a81c300fe0cbc2e28035037a022c05183d31b6a02d608e80a881470184065407f80aa02e4579876080a3046c02a814d05d2026c0088005022a042409a8ed70c320bfc17a8573075203f476380e3051203ac23c80ca800b046c00280a500a201fc06580a30005014602a861b0aee05340288107010a0042028c61b00a201be005800280a3186c2bb857300de147c05a8245000a01540a6857b036e0ba40848e050196000c2f48050816b001402a861b0aee05342bd81b705d2185c2b9806f0136042470286950bd20bfc17a83030d6a0044042802707520164065861f006a12b46e38051877a029c0b6807300a202a64d182db12f101466db8dab1b5e36840288d608023017c001400580aa186c2bb814d0af60ba404d8573022a042405a81130eb20bfc17a830101d600140088b37018602a405f8fa4818715ec01380d1050d02d608480b5014a001205ac61b0ae601bc32b80df0c2e15dc28f827b0386015404d857b022a04240548027051a029407540a9818e0eb2037c61b0c2e15dc313406585ea044a02dc037002e016c33f818b01cd016e01b80170cfe19dc09c80e71d8e05f202ccbab01a5012e04e80850095013600e856102dd00ce12782af00ca2a5a004c05b0236024407680090ece0bac011802b80de3922004c0910236016c07680d501f2031c04b80090006030c05083b709460f3c01580590066129429e80b50c3201340e180a906a207f415f863705d502d601080910236016c07680d50186000c1e780a1094603e401580590066129429e807b007100ae048811b00b603b406a8003018600ac04380148057025c07c8003018603b40488009018e046c02d80d50042040405a816b07a600ac0ac80cf04ad02d62f180b503f5040606a80f702ed035617481b701aa3922076c0910006030c1e7811b004203b207cc00301860f3c02d811b0042024401b80ed81da160a02dc0c3012e02441b9805b0195030e04b80910186032408d8021184e05943b380ef0f0a3ef40b440ef9f7a1862061c11b00060084048820f0b06030c076c5370c1e16cc38486b70249030e04880c9041e011c2c18003014e046c0108071001e185c74b85570b163d4409280e71f961a740618a16808f011c71a40c38186265c4ca40d585d206dc03740cf8362096a02dc05b02bd027e68b823d1c3501be726823b1c8d019e0338027008e01260018027001e317c1e787c9013e028c049824b02363f2423e804902020c141728d910cea375c0f9895d137626bc08689b08093009c27c801d08fa1f241e780a31f92046c1258e9709be117c09585590c2e01bc02480cf0a22096432b8581005a3f440b840cf8ab204ac23e81f900863ad407c86791f96190408880e68093009c27c801d08fa137c22f83cf018a3a5c62f8f050092196c0b881a7030e01a2037c2eb05ca196c0fc4067804e156c7a680830c2e087c065811b006a092c23e845100ce1f2474b80a31da63f2403582eb05ca0584782817080d711f416081d500e60c1407c80ad028a14a44ca4067804e156c0418617043e11f422880cb006a026c08d8f4d00de3b7c013847d08a2019c62482c11b8e08640358305089e191406a8303022603ba037c55b0106185c17582e5039e07241048ec30c8a0e940fc85cb18923b72023cd25047a38ca013c0cf002a04dc048811b01362f5430d82eb00460e8c72480ed1b22391c0238271004e17a4099878b0dfa01ba09bc11b17aa0bac0118d2e822301cc03140cf819201b61e78002801f003c09b40318dae28fa017c44902ba129c0f285e6801f3b4c0c18d3b1cf638846c68dbd001e365c01380cf00da14ac29d83891bce09ac0ce815b005e39d439483810bca00c4740406d8ab636346de8c2708623b4c7108581032e39ac088838100da0a74740400f830639ec76f8c27001e34ec73583cf0222025c093400f830632bc69d8e7b0ab6309c76f800f1cd604440c483bb0b1a185c0414189995a00d422741839a7608dc735417d9ce2350411e8e6482ef186401c4167820e0844172412182420ba20abc6cd0025052608d8124827700540a4800302ae032409d8c2702cd05260a4800282cf0334003805b02cd05d62ad808282e73b4c7dd81d8817702ec01c4169823607aa0afc03d07090226003803d01120dcc01b410f843205e401b810f019601f40af410f81360864624810f006e059e7da8618821f05e46248037021e3b720b2c02305d6045a044c2190136032c62480970111057e087829082b338d471c823b1c6503360ac80cc829300741e6849d009500260528008827704ec0a48d370276))) (q (ReplayFast.packedGroup 6 0x8c0f88d58805b001c0654029814e006400880830aba014c08d801e8023004400cc019006d00966ef823d1a15008e6f0802b1bbd004608d8023005a0042011c13b0086020408d80110c1e001c00980170042008c17280f70249008e0528009000e004c00b81c905ba041c6818003023602fc008860f0012001c00980170392073c02385e9032e0984018801f005238746f08e6d0046356a008c009000e004c00b81c9027204ec30b80110086000c05280b500e2046c03c8e97018a009416e8167020e01a40f6402582360b940a08124802304ec04b802502360042012c007008e04ec0aa8048802304ec30b85c7000e004c00b8021013600242ba813900ea049408480a51e0a17440e2824505ca00c401781f90672018422f80f3002204641e780250126019401e8a17024606043888e9b025e260a004c13b00e6046c003803b001204ec01f85830ab6087c1038d70801304ec0038035023600fc2c180730012032c0208f4d0ab611446b88f510a6e14ec33c804b04ae0424782811300a23b241748201049601aa025c067007d010609d8007023601cc01dc013002e0ba401d82ea807f04ec08d800702ca01cc009811705d200ee782800c8043008409d402d8c1e00b2019c5b3002900b630b8537000616cc02540298056377c014809e805708f40544029808e17a40678d571cc202cc699401f818a007609d8007004202940658013003a03dc09a8381003e00a4021810700d2005c0b3802c805304ec09a8381000e008401a8513089a195c08580bd017600da00fc13b026a001c1c08ab90d2a008401a801f089a12b401b86ab0c2e01da00fc13b026a001c1c0802101ee010c5d386f3006e01dc0408028803b038400a801d0276001c0108035014a032c30c86170b2614dc0458001003e15d403a84ad00c2053c001401f84ae16cc01d401d800e032c0cb80150c3205ec0188067003d001e0038033002a006400e81790cf200ac00485810a32018c10a403b845e02dc1288217157a1b34564402b8032005400981d30192031c036860f086600c40158e4f007e3952015c131009e394200ec11b0006049406483cf0032005406384330066001c00985370c1e16942118073017e074c7288e4f003a35f200cc11b002a00cc00380130c32186c2e38593000602942d9816b0b5e049402a809b0212175400c807b018e00c40a780570056056406a80d1039a0644314803d1306272c01d80af010e35aa01ec0b9013100ee50b89b305262592019c0c9000e02440428015000a046c01d8002800f04ec01983a7000d00ce09d83ab00de04ea003c0150006001c30c402383e21c2a00ec3df0061001e00e8007012a0eaa00cc05505863edc35b4013802a00cc0098f0502360c140df81b7023e00f40848005013a10c433b8687058e000c06d809b04c2052c02e80230d6e39f430783cf0192016c7a68edd1d9236fc5d880191b32088471140199a5a348414a80188047195c0e285d10179004e009811b0d8200cc020803d02ae285c00189410b6615a43e783050046369c1e7817102fe031413f40418162055c08d8a148067005408d807f0cfe1a2402f80410cee00cc02c8005017e28444fa80a51306036407a808c80670014094805700aa053416380330272008a019c005017e01541aa814d006604e429c80731d0901fe02f8149008302840608041015601fc58586188143000c4a085b30ad20c14050800501d2041423e40a18c3a1f7c585861080bf0b1c02f81790236000c4a085b30ad20f2c3e78023060a002c17b82f500260af434886cd030a259450889e109c204b45078e9701e1017e08d80a10006049402f800508f9028608d80030cee1a1c0928055000a1adc06b805f0ba202fc0398305027a30640fc8e86801b000c07d800c80ff162403f400d8d420032043cde10476379202bc0cd08fa01cc01b80a50236032400180a10772015c00a8079024a021c083821101a30c14172802a819f08f405480308187130c0fa40bf8062080c021813b0236000c50880790dae294205ac60f00d9007e023801f016a08f40d18e1a816b02a468681991a3102a61ed8d3c807704944a080ff0b6600ea025c5a50846049200ec01d0095028e08d803880e7002423e40678ab60a446c68edf08663b4c0cb813b0236032c0048d711ea20e0409385370a76007c039812100cd004609c8005007a3c1402a809b0276183c2e881f9048a071420882ff06020c0c1fa86450892028c22f803500223c4422080ca8147087c31e8fb480ff14f40e140778256014c09a4031823601fc009800300ee2504018407780ee0014051847d1e0a026c282896a8147000c03b8079006300c45064081800601e63e785b305f6185c03c861a80ff046c3668a0c80ef046c09d800501c101966808d85047a360a030c411081a11f2021c47d027500ee013847c802331247a580770205002e0bc80651d85001605280430236001402a8115002215dc2b9857b0c1e05341758023026a3b5c0f382f50076000c00e85b717a6002c025807300c1013e1ef8d7c807f0f6c1f08d7e807705e4027401180aa045402180a5023600140848011010a00fc06b82e5060a01fc33e803b00c2018e2d9800280c3041c3228063015236e201fc6190baa19ec00285930002015404d80430236042435a8003003a16bc2db85b3029e) (q (ReplayFast.packedGroup 4 0x4019800501b900060038000800b000400a8005023600340134007802a00140a44001800e026c001800b0276046c0088001001e04f4004400f984e0042004c01101de00e2000c00b027600d408d80110042004c0078117001200e403e86190c36032c2b08593079200040a8400982760044228844b006a046c0048021026a035c089856105ca0c0c0b98fe50502058a007c0110016046c05281750ab6098414880311da600742e3860f001e0524084803d142e26cc4b289830186272a005c13b006a0044004800b000615a44a085b300ba1f3c26f80790c8e186c30b8edf184e054c7aa8be88017002c09d801102ea046c0048c631da60e040cf81d9002e051c172802d04120dcc1488143012e3f6a00bc2810395002e09d801102ea086408d801708fa043c22883cf00163b4c026801e802f04ec00881750432046c04b8089055e0f3c7de801e80230024010813b0022006409c808300a6146428b855d002e006c011869302f2086406080a5008a0854056801d05f6023c21240238022006403b80a2802f00a401680110032014c00480210046046c0638077008e004c05d860d002e08640e780250a6a00ac6ab81f104d9008e014802d00220064029812b0012008408d80c700ee011c736817d002602ec2fc86af002e08645cd8b1d039e) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23484 : (runProg 6 (evenMask 217) (s23484,get4 s23484 0) p23484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [12, 60] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h12 h34 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4078 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1140,(R (R Z4997 u12 12) u76 76),Z1140,Z1140⟩,⟨(R Z2056 u8 8),(R Z6138 u104 104),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u64 Z2854 64),Z7553,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u72 Z186 72),Z4252,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1348,Z5164,Z1348,Z1348⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6470 u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3066 60),(R (R Z7761 u34 34) u98 98),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z558,Z4576,Z558,Z558⟩,⟨(R u93 Z1490 93),(R Z5423 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6738 u34 34) u98 98),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3375⟩,⟨⟨Z968,(R (R Z4925 u12 12) u76 76),Z968,Z968⟩,⟨Z1789,Z5752,Z1789,Z1789⟩,⟨(R Z2678 u124 124),Z7124,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4101 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R (R Z5016 u12 12) u76 76),Z1167,Z1167⟩,⟨Z2165,(R (R Z6256 u34 34) u98 98),Z2165,Z2165⟩,⟨(R u113 Z2928 113),(R (R Z7592 u34 34) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4364,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1382,Z5263,Z1382,Z1382⟩,⟨(R u109 Z2321 109),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3202⟩,⟨⟨(R Z694 u16 16),(R Z4635 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5524 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),Z6816,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3463⟩,⟨⟨Z994,(R (R Z4945 u12 12) u76 76),Z994,Z994⟩,⟨Z1838,Z5864,Z1838,Z1838⟩,⟨Z2757,Z7309,Z2757,Z2757⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4134,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1214,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1214,Z1214⟩,⟨Z2211,Z6377,Z2211,Z2211⟩,⟨(R Z2993 u124 124),(R (R Z7663 u88 88) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4439 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1410,Z5331,Z1410,Z1410⟩,⟨(R u45 Z2338 45),(R Z6572 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4696,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1564 29),Z5587,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),(R (R Z6846 u34 34) u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3540⟩,⟨⟨Z1017,(R (R Z4962 u12 12) u76 76),Z1017,Z1017⟩,⟨(R Z1945 u34 34),Z6004,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2782,(R Z7489 u88 88),Z2782,Z2782⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4183,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1310,Z5062,Z1310,Z1310⟩,⟨Z2242,Z6436,Z2242,Z2242⟩,⟨Z3044,(R (R Z7737 u34 34) u98 98),Z3044,Z3044⟩⟩,⟨⟨Z495,Z4531,Z495,Z495⟩,⟨Z1450,Z5372,Z1450,Z1450⟩,⟨(R u45 Z2394 45),(R Z6618 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3318⟩,⟨⟨Z922,(R (R Z4908 u12 12) u76 76),Z922,Z922⟩,⟨(R Z1627 u16 16),Z5713,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2613 113),Z7057,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3591⟩,⟨⟨(R u29 Z1044 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1996,(R (R Z6064 u34 34) u98 98),Z1996,Z1996⟩,⟨(R Z2836 u103 103),(R (R (R Z7523 u34 34) u98 98) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4083 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1145 u88 88),(R (R Z5002 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2096 45),Z6154,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u64 Z2858 64),(R (R (R Z7568 u34 34) u88 88) u98 98),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u65 Z226 65),Z4280,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,Z5194,Z1355,Z1355⟩,⟨(R u45 Z2300 45),(R Z6486 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7803 u104 104),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4592 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1494 93),Z5442,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),Z6795,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3390⟩,⟨⟨Z980,(R (R Z4930 u12 12) u76 76),Z980,Z980⟩,⟨Z1815,(R Z5767 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2708 113),Z7202,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4106 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1193,Z1193⟩,⟨(R Z2183 u98 98),Z6270,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2946,(R (R (R Z7633 u34 34) u88 88) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z292,Z4379,Z292,Z292⟩,⟨Z1388,Z5294,Z1388,Z1388⟩,⟨(R u109 Z2325 109),(R (R Z6546 u34 34) u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u80 Z709 80),(R Z4647 u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1527 93),Z5536,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),(R Z6822 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3488⟩,⟨⟨Z998,(R (R Z4950 u12 12) u76 76),Z998,Z998⟩,⟨Z1864,Z5931,Z1864,Z1864⟩,⟨Z2768,(R Z7320 u88 88),Z2768,Z2768⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4147,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1225 u8 8),(R (R Z5040 u12 12) u76 76),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2215,Z6394,Z2215,Z2215⟩,⟨(R Z2998 u124 124),(R (R (R Z7689 u34 34) u98 98) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4471,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1414,Z5339,Z1414,Z1414⟩,⟨(R u109 Z2358 109),Z6580,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4707,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),Z5604,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2578 49),Z6948,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3547⟩,⟨⟨Z1024,(R (R Z4967 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1960,Z6016,Z1960,Z1960⟩,⟨Z2795,Z7494,Z2795,Z2795⟩,Z3854⟩⟩,⟨⟨⟨Z139,Z4206,Z139,Z139⟩,⟨Z1321,Z5083,Z1321,Z1321⟩,⟨(R u60 Z2250 60),Z6444,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3049 u124 124),(R (R (R Z7742 u34 34) u98 98) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4538,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5376,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2409 109),Z6636,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3327⟩,⟨⟨Z930,(R (R Z4912 u12 12) u76 76),Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5728 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7085 u34 34) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3614⟩,⟨⟨(R u93 Z1082 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2003,Z6094,Z2003,Z2003⟩,⟨Z2840,(R (R Z7527 u34 34) u98 98),Z2840,Z2840⟩,(R (R Z4055 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4090 u12 12) u76 76) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1151,(R (R Z5006 u12 12) u76 76),Z1151,Z1151⟩,⟨(R u109 Z2121 109),(R (R Z6196 u34 34) u98 98),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7576 u88 88),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z244,Z4314,Z244,Z244⟩,⟨Z1359,Z5225,Z1359,Z1359⟩,⟨(R u109 Z2313 109),(R Z6502 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7813 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4607,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z5460,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),Z6800,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3451⟩,⟨⟨Z985,(R (R Z4935 u12 12) u76 76),Z985,Z985⟩,⟨Z1824,Z5810,Z1824,Z1824⟩,⟨Z2731,(R (R Z7238 u34 34) u98 98),Z2731,Z2731⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4115 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1198 u88 88),(R (R Z5025 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z6286,Z2189,Z2189⟩,⟨Z2965,(R Z7641 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z322 u8 8),(R Z4392 u103 103),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1395,Z5317,Z1395,Z1395⟩,⟨(R u45 Z2330 45),(R (R Z6554 u34 34) u98 98),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3237⟩,⟨⟨(R Z748 u16 16),Z4659,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),Z5545,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),Z6833,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3495⟩,⟨⟨Z1002,(R (R Z4954 u12 12) u76 76),Z1002,Z1002⟩,⟨(R (R Z1870 u98 98) u104 104),Z5978,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2773,(R Z7336 u88 88),Z2773,Z2773⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,(R (R Z6410 u34 34) u98 98),Z2223,Z2223⟩,⟨(R u60 Z3009 60),Z7701,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4507,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,Z5350,Z1424,Z1424⟩,⟨(R u109 Z2362 109),Z6594,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4719,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5645,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),Z6953,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3570⟩,⟨⟨Z1031,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1031,Z1031⟩,⟨(R Z1974 u104 104),Z6030,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2815,(R Z7503 u88 88),Z2815,Z2815⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4223 u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1333,Z5114,Z1333,Z1333⟩,⟨Z2269,(R (R (R Z6454 u34 34) u88 88) u98 98),Z2269,Z2269⟩,⟨(R u60 Z3054 60),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z511 u76 76),Z4548,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5382 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2421 109),Z6648,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3339⟩,⟨⟨Z934,(R (R Z4916 u12 12) u76 76),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5734,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2651,Z7090,Z2651,Z2651⟩,Z3642⟩,⟨⟨Z1107,(R (R Z4989 u12 12) u76 76),Z1107,Z1107⟩,⟨Z2035,Z6120,Z2035,Z2035⟩,⟨(R u64 Z2845 64),Z7533,(R u64 Z2845 64),(R u64 Z2845 64)⟩,(R (R Z4063 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4095 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1156,(R (R Z5011 u12 12) u76 76),Z1156,Z1156⟩,⟨(R Z2157 u34 34),Z6242,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z7583,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z267,Z4336,Z267,Z267⟩,⟨Z1370,Z5236,Z1370,Z1370⟩,⟨(R u109 Z2317 109),Z6520,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4619,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5497,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),Z6809,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3456⟩,⟨⟨Z990,(R (R Z4939 u12 12) u76 76),Z990,Z990⟩,⟨Z1828,(R Z5831 u103 103),Z1828,Z1828⟩,⟨Z2749,(R (R Z7255 u34 34) u98 98),Z2749,Z2749⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4120 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1205,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1205,Z1205⟩,⟨Z2205,(R (R Z6362 u34 34) u98 98),Z2205,Z2205⟩,⟨Z2989,(R (R (R Z7646 u34 34) u88 88) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z329 72),Z4415,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1406,Z5325,Z1406,Z1406⟩,⟨(R u45 Z2334 45),(R (R Z6562 u34 34) u98 98),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u80 Z806 80),Z4679,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1553,(R Z5565 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R (R Z6842 u34 34) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3506⟩,⟨⟨Z1006,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1006,Z1006⟩,⟨(R u109 Z1906 109),(R (R Z5992 u34 34) u98 98),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,Z7350,Z2777,Z2777⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4167,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1299 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2235,(R Z6418 u104 104),Z2235,Z2235⟩,⟨Z3038,(R (R (R Z7733 u34 34) u98 98) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z459,Z4520,Z459,Z459⟩,⟨(R Z1434 u12 12),Z5363,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2384 45),(R Z6606 u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u64 Z3280 64)⟩,⟨⟨Z906,(R (R Z4904 u12 12) u76 76),Z906,Z906⟩,⟨(R u93 Z1594 93),(R Z5664 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3578⟩,⟨⟨(R Z1038 u88 88),(R (R Z4975 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1982,Z6050,Z1982,Z1982⟩,⟨Z2822,Z7513,Z2822,Z2822⟩,Z3880⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4239,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1344,Z5142,Z1344,Z1344⟩,⟨(R Z2290 u76 76),(R (R Z6462 u88 88) u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u60 Z3060 60),(R (R Z7752 u34 34) u98 98),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z550,Z4555,Z550,Z550⟩,⟨(R u93 Z1486 93),Z5401,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u64 Z2452 64),Z6692,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3355⟩,⟨⟨Z959,(R (R Z4921 u12 12) u76 76),Z959,Z959⟩,⟨Z1782,Z5745,Z1782,Z1782⟩,⟨Z2667,(R Z7099 u104 104),Z2667,Z2667⟩,Z3671⟩,⟨⟨Z1119,(R (R Z4993 u12 12) u76 76),Z1119,Z1119⟩,⟨Z2044,(R (R Z6130 u34 34) u98 98),Z2044,Z2044⟩,⟨(R u64 Z2849 64),Z7537,(R u64 Z2849 64),(R u64 Z2849 64)⟩,(R (R Z4068 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4079 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1142 u88 88),(R (R Z4998 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2083,(R Z6140 u104 104),Z2083,Z2083⟩,⟨(R u64 Z2855 64),Z7555,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z191 u76 76),Z4256,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1349,(R Z5167 u103 103),Z1349,Z1349⟩,⟨(R u45 Z2297 45),(R Z6478 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3067 60),(R Z7770 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z559 u76 76),Z4583,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1491 93),Z5426,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),Z6766,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3378⟩,⟨⟨Z969,(R (R Z4926 u12 12) u76 76),Z969,Z969⟩,⟨(R Z1812 u103 103),(R Z5753 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2679 u124 124),(R (R Z7128 u34 34) u98 98),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3684⟩⟩,⟨⟨⟨Z35,(R (R Z4102 u12 12) u76 76),Z35,Z35⟩,⟨Z1172,(R (R Z5017 u12 12) u76 76),Z1172,Z1172⟩,⟨Z2166,Z6258,Z2166,Z2166⟩,⟨(R u113 Z2933 113),(R (R Z7595 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4367,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1383,(R Z5269 u103 103),Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z695 u16 16),(R Z4636 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),Z5526,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),(R Z6818 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3464⟩,⟨⟨Z995,(R (R Z4946 u12 12) u76 76),Z995,Z995⟩,⟨Z1852,Z5868,Z1852,Z1852⟩,⟨Z2762,(R (R Z7310 u34 34) u98 98),Z2762,Z2762⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4135,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1216,(R (R Z5036 u12 12) u76 76),Z1216,Z1216⟩,⟨Z2212,Z6378,Z2212,Z2212⟩,⟨(R Z2994 u124 124),(R Z7667 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4455,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1411,(R Z5332 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2339 45),Z6574,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4702,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1565 29),(R Z5600 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,Z6887,Z2575,Z2575⟩,Z3542⟩,⟨⟨Z1018,(R (R Z4964 u12 12) u76 76),Z1018,Z1018⟩,⟨(R Z1946 u34 34),Z6006,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2783,Z7490,Z2783,Z2783⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4187,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1315,Z5068,Z1315,Z1315⟩,⟨Z2243,Z6438,Z2243,Z2243⟩,⟨(R Z3046 u124 124),(R (R Z7738 u34 34) u98 98),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z502,Z4534,Z502,Z502⟩,⟨(R Z1461 u124 124),Z5373,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2395 45),(R Z6620 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3319⟩,⟨⟨Z924,(R (R Z4909 u12 12) u76 76),Z924,Z924⟩,⟨(R u80 Z1638 80),Z5716,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2614 113),Z7082,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3594⟩,⟨⟨(R u93 Z1070 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1998,Z6066,Z1998,Z1998⟩,⟨(R Z2837 u103 103),(R (R Z7524 u34 34) u98 98),(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R (R Z4050 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4086 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1147 u88 88),(R (R Z5003 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2110 109),Z6156,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2859,(R (R Z7570 u88 88) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z4300,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,Z5198,Z1356,Z1356⟩,⟨(R u45 Z2302 45),(R (R Z6494 u34 34) u98 98),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3072 60),(R Z7804 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4595,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1495 93),Z5454,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),(R (R Z6796 u34 34) u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3417⟩,⟨⟨Z981,(R (R Z4931 u12 12) u76 76),Z981,Z981⟩,⟨(R Z1817 u103 103),Z5781,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2713 113),(R Z7203 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4107 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1195 u88 88),(R (R Z5022 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2184 u98 98),Z6272,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u60 Z2958 60),(R (R Z7635 u88 88) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z298,Z4380,Z298,Z298⟩,⟨Z1390,Z5301,Z1390,Z1390⟩,⟨(R u109 Z2326 109),(R (R Z6548 u34 34) u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3209⟩,⟨⟨Z722,(R Z4648 u103 103),Z722,Z722⟩,⟨(R u93 Z1528 93),Z5537,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,(R Z6823 u88 88),Z2522,Z2522⟩,Z3489⟩,⟨⟨Z999,(R (R Z4951 u12 12) u76 76),Z999,Z999⟩,⟨(R (R Z1865 u98 98) u104 104),Z5943,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2769,Z7321,Z2769,Z2769⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4148,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1226 u8 8),(R (R Z5041 u12 12) u76 76),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2217,(R Z6402 u88 88),Z2217,Z2217⟩,⟨Z2999,(R (R Z7690 u34 34) u98 98),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4483 u103 103),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u60 Z1417 60),Z5342,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2359 109),Z6586,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4715,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z5606,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),(R (R Z6949 u34 34) u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3563⟩,⟨⟨Z1025,(R (R Z4968 u12 12) u76 76),Z1025,Z1025⟩,⟨(R (R Z1971 u98 98) u104 104),Z6020,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2797,Z7495,Z2797,Z2797⟩,Z3860⟩⟩,⟨⟨⟨Z141,Z4211,Z141,Z141⟩,⟨Z1327,Z5097,Z1327,Z1327⟩,⟨(R u60 Z2254 60),(R Z6449 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3050 u124 124),(R (R (R Z7743 u34 34) u98 98) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4539,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5378,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2411 109),Z6638,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3333⟩,⟨⟨Z931,(R (R (R Z4913 u12 12) u76 76) u103 103),Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5730 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,Z7086,Z2628,Z2628⟩,Z3615⟩,⟨⟨(R u93 Z1083 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2031,Z6106,Z2031,Z2031⟩,⟨Z2841,(R (R Z7528 u34 34) u98 98),Z2841,Z2841⟩,(R (R Z4056 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1153,(R (R Z5007 u12 12) u76 76),Z1153,Z1153⟩,⟨(R u109 Z2122 109),Z6212,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7578 u34 34) u98 98),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z247,Z4320,Z247,Z247⟩,⟨Z1360,Z5226,Z1360,Z1360⟩,⟨(R u109 Z2314 109),(R Z6504 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7833,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4608,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),Z5469,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),(R Z6806 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3452⟩,⟨⟨Z986,(R (R Z4936 u12 12) u76 76),Z986,Z986⟩,⟨Z1825,Z5816,Z1825,Z1825⟩,⟨Z2734,Z7241,Z2734,Z2734⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4116 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1199 u88 88),(R (R Z5027 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2197,Z6350,Z2197,Z2197⟩,⟨Z2978,(R (R (R Z7643 u34 34) u88 88) u98 98),Z2978,Z2978⟩⟩,⟨⟨(R Z323 u8 8),Z4395,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1396,Z5318,Z1396,Z1396⟩,⟨(R u45 Z2331 45),(R (R Z6556 u34 34) u98 98),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3254⟩,⟨⟨Z750,Z4667,Z750,Z750⟩,⟨(R u93 Z1535 93),Z5547,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2529 49),(R (R Z6839 u34 34) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3498⟩,⟨⟨Z1003,(R (R Z4955 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1871,(R Z5982 u88 88),Z1871,Z1871⟩,⟨Z2774,(R Z7341 u88 88),Z2774,Z2774⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4159 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,(R (R Z6412 u34 34) u98 98),Z2224,Z2224⟩,⟨Z3015,(R Z7706 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u65 Z441 65),Z4515,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1426 60),Z5353,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2363 109),Z6596,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4730,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5646,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2590 49),(R Z6971 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3572⟩,⟨⟨Z1035,(R (R Z4972 u12 12) u76 76),Z1035,Z1035⟩,⟨(R Z1975 u98 98),Z6034,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2817,(R Z7505 u88 88),Z2817,Z2817⟩,Z3874⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4224 u103 103),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1335,Z5116,Z1335,Z1335⟩,⟨Z2270,(R (R (R Z6456 u34 34) u88 88) u98 98),Z2270,Z2270⟩,⟨(R u64 (R u60 Z3057 60) 64),(R (R Z7748 u34 34) u98 98),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z512,Z4550,Z512,Z512⟩,⟨(R u29 Z1483 29),Z5388,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2424 109),Z6658,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3351⟩,⟨⟨Z936,(R (R Z4917 u12 12) u76 76),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5736,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2660,Z7091,Z2660,Z2660⟩,Z3645⟩,⟨⟨Z1108,(R (R Z4990 u12 12) u76 76),Z1108,Z1108⟩,⟨Z2036,(R Z6122 u88 88),Z2036,Z2036⟩,⟨Z2846,Z7534,Z2846,Z2846⟩,(R (R Z4064 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4098 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1158,Z1158⟩,⟨Z2159,(R Z6246 u88 88),Z2159,Z2159⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R Z7588 u34 34) u98 98),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z270 u8 8),Z4351,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1374,Z5243,Z1374,Z1374⟩,⟨(R u109 Z2318 109),Z6526,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3158⟩,⟨⟨Z671,Z4620,Z671,Z671⟩,⟨(R u29 Z1503 29),Z5502,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2513 113),(R Z6810 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3458⟩,⟨⟨Z991,(R (R Z4940 u12 12) u76 76),Z991,Z991⟩,⟨Z1835,(R Z5834 u103 103),Z1835,Z1835⟩,⟨Z2750,Z7275,Z2750,Z2750⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4123,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1206,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1206,Z1206⟩,⟨Z2206,Z6366,Z2206,Z2206⟩,⟨Z2990,(R (R Z7660 u88 88) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z331 72),Z4427,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1407,Z5328,Z1407,Z1407⟩,⟨(R u45 Z2335 45),(R (R Z6563 u34 34) u98 98),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4687,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1554 29),Z5575,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2552 113),(R (R Z6843 u34 34) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3527⟩,⟨⟨Z1007,(R (R Z4959 u12 12) u76 76),Z1007,Z1007⟩,⟨(R Z1920 u103 103),Z5994,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,Z7351,Z2778,Z2778⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4171,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1304,(R (R Z5052 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2237,Z6422,Z2237,Z2237⟩,⟨Z3041,(R (R Z7734 u34 34) u98 98),Z3041,Z3041⟩⟩,⟨⟨Z478,(R Z4523 u103 103),Z478,Z478⟩,⟨Z1440,Z5364,Z1440,Z1440⟩,⟨(R u45 Z2385 45),(R Z6608 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z907,(R (R Z4905 u12 12) u76 76),Z907,Z907⟩,⟨(R u93 Z1595 93),Z5671,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2604 113),(R Z7001 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3579⟩,⟨⟨(R Z1040 u88 88),(R (R Z4977 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1983,(R Z6054 u88 88),Z1983,Z1983⟩,⟨Z2828,Z7516,Z2828,Z2828⟩,Z3881⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4247,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1345,Z5144,Z1345,Z1345⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6464 u88 88) u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3061 60),(R (R Z7754 u34 34) u98 98),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z554,(R Z4560 u103 103),Z554,Z554⟩,⟨(R u93 Z1487 93),Z5403,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2457 u16 16),Z6694,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3357⟩,⟨⟨Z960,(R (R Z4922 u12 12) u76 76),Z960,Z960⟩,⟨Z1783,Z5746,Z1783,Z1783⟩,⟨Z2673,(R (R Z7110 u88 88) u104 104),Z2673,Z2673⟩,Z3672⟩,⟨⟨Z1120,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1120,Z1120⟩,⟨(R Z2053 u8 8),(R (R Z6132 u34 34) u98 98),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2850,Z7546,Z2850,Z2850⟩,(R (R Z4071 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4080 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u88 88),(R (R Z5000 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),Z6142,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2856,Z7562,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z195 1),Z4258,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,Z5181,Z1353,Z1353⟩,⟨(R u45 Z2298 45),(R Z6482 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7779,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R Z560 u76 76),Z4584,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1492 93),Z5432,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2495 49),Z6770,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3384⟩,⟨⟨Z971,(R (R Z4928 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1813 u103 103),Z5754,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2680 u124 124),(R (R (R Z7129 u34 34) u98 98) u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4103 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1187,(R (R Z5019 u12 12) u76 76),Z1187,Z1187⟩,⟨Z2174,Z6260,Z2174,Z2174⟩,⟨(R u113 Z2934 113),(R Z7608 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4368,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1384,Z5283,Z1384,Z1384⟩,⟨(R u109 Z2323 109),(R (R Z6542 u34 34) u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z696,(R Z4643 u103 103),Z696,Z696⟩,⟨(R u29 Z1509 29),Z5527,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z6819 u34 34) u88 88) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3465⟩,⟨⟨Z996,(R (R Z4947 u12 12) u76 76),Z996,Z996⟩,⟨Z1853,Z5871,Z1853,Z1853⟩,⟨Z2763,Z7311,Z2763,Z2763⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1222 u8 8),(R (R Z5037 u12 12) u76 76),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2213,Z6379,Z2213,Z2213⟩,⟨(R Z2995 u124 124),(R Z7673 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4456,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1412,Z5334,Z1412,Z1412⟩,⟨(R u109 Z2356 109),Z6578,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4703,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1567 29),Z5601,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),Z6918,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3545⟩,⟨⟨Z1019,(R (R Z4965 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1948,Z6008,Z1948,Z1948⟩,⟨Z2785,(R (R Z7491 u34 34) u98 98),Z2785,Z2785⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4188,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1316,Z5069,Z1316,Z1316⟩,⟨(R u60 Z2245 60),Z6440,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3047 u124 124),(R (R Z7739 u34 34) u98 98),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z504,Z4535,Z504,Z504⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5374 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2397 45),(R Z6622 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3320⟩,⟨⟨Z926,(R (R Z4910 u12 12) u76 76),Z926,Z926⟩,⟨(R u80 Z1644 80),Z5719,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2615 113),(R Z7083 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3595⟩,⟨⟨(R u93 Z1076 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1999,Z6078,Z1999,Z1999⟩,⟨(R Z2838 u103 103),(R (R Z7525 u34 34) u98 98),(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R (R Z4051 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4087 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1148,Z1148⟩,⟨(R u109 Z2115 109),Z6164,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2860 64),(R Z7571 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4308,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,Z5199,Z1357,Z1357⟩,⟨(R u45 Z2307 45),(R (R Z6496 u34 34) u98 98),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u60 Z3076 60),(R Z7806 u104 104),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z618,Z4599,Z618,Z618⟩,⟨(R u93 Z1496 93),Z5458,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),Z6797,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3422⟩,⟨⟨Z983,(R (R Z4932 u12 12) u76 76),Z983,Z983⟩,⟨Z1818,(R Z5792 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2719 113),Z7206,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4108 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u88 88),(R (R Z5023 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2185,Z6278,Z2185,Z2185⟩,⟨(R u60 Z2959 60),(R Z7637 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z300,Z4386,Z300,Z300⟩,⟨Z1393,Z5306,Z1393,Z1393⟩,⟨(R u109 Z2328 109),(R (R Z6550 u34 34) u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3211⟩,⟨⟨Z724,Z4651,Z724,Z724⟩,⟨(R u93 Z1530 93),Z5540,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2523 49),(R Z6827 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3491⟩,⟨⟨Z1000,(R (R Z4952 u12 12) u76 76),Z1000,Z1000⟩,⟨(R (R Z1866 u98 98) u104 104),Z5966,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2771,Z7323,Z2771,Z2771⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4149,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2218,Z6406,Z2218,Z2218⟩,⟨(R u60 Z3005 60),(R (R Z7691 u34 34) u98 98),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z406,Z4495,Z406,Z406⟩,⟨(R u60 Z1420 60),Z5345,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2360 109),Z6588,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4716,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5608,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),Z6950,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3564⟩,⟨⟨Z1029,(R (R Z4969 u12 12) u76 76),Z1029,Z1029⟩,⟨(R (R Z1972 u98 98) u104 104),Z6022,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2807,(R Z7501 u88 88),Z2807,Z2807⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4212,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1329,Z5104,Z1329,Z1329⟩,⟨(R u60 Z2256 60),(R Z6450 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3051,(R (R (R Z7744 u34 34) u98 98) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z508 u76 76),Z4540,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1473 29),Z5380,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2412 109),Z6644,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3335⟩,⟨⟨Z932,(R (R Z4914 u12 12) u76 76),Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5731 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2645 60),Z7088,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3619⟩,⟨⟨Z1091,(R (R Z4986 u12 12) u76 76),Z1091,Z1091⟩,⟨Z2032,Z6114,Z2032,Z2032⟩,⟨Z2843,(R (R Z7529 u34 34) u98 98),Z2843,Z2843⟩,(R (R Z4058 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1154,(R (R Z5008 u12 12) u76 76),Z1154,Z1154⟩,⟨(R u109 Z2128 109),Z6218,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7580 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z256,Z4327,Z256,Z256⟩,⟨Z1368,(R Z5227 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2315 109),Z6510,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7838,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4615,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,Z5477,Z1500,Z1500⟩,⟨(R u113 Z2510 113),Z6807,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3454⟩,⟨⟨Z988,(R (R Z4937 u12 12) u76 76),Z988,Z988⟩,⟨Z1826,(R Z5826 u103 103),Z1826,Z1826⟩,⟨Z2742,Z7245,Z2742,Z2742⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4118 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1202,(R (R Z5028 u12 12) u76 76),Z1202,Z1202⟩,⟨Z2198,(R Z6354 u88 88),Z2198,Z2198⟩,⟨Z2979,(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z325 u8 8),Z4403,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1401,(R Z5319 u103 103),Z1401,Z1401⟩,⟨(R u45 Z2332 45),(R (R Z6558 u34 34) u98 98),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3255⟩,⟨⟨Z776,Z4671,Z776,Z776⟩,⟨(R u93 Z1536 93),Z5550,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3501⟩,⟨⟨Z1004,(R (R Z4956 u12 12) u76 76),Z1004,Z1004⟩,⟨(R u45 Z1873 45),Z5986,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2775,(R (R Z7343 u34 34) u98 98),Z2775,Z2775⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4163,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1292 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,Z6414,Z2225,Z2225⟩,⟨Z3018,(R Z7708 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),Z4516,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1428 60),Z5357,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2365 109),(R Z6602 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z883,Z4731,Z883,Z883⟩,⟨(R u93 Z1592 93),Z5657,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2591 49),(R Z6984 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3574⟩,⟨⟨(R Z1036 u88 88),(R (R Z4973 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),Z6038,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2818,(R Z7506 u88 88),Z2818,Z2818⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4227,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1336,(R Z5140 u103 103),Z1336,Z1336⟩,⟨Z2273,(R Z6458 u88 88),Z2273,Z2273⟩,⟨(R u64 (R u60 Z3058 60) 64),(R (R Z7749 u34 34) u98 98),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z531,Z4551,Z531,Z531⟩,⟨(R u93 Z1484 93),Z5389,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6666,Z2435,Z2435⟩,Z3352⟩,⟨⟨Z941,(R (R Z4919 u12 12) u76 76),Z941,Z941⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨Z2661,Z7093,Z2661,Z2661⟩,Z3649⟩,⟨⟨Z1111,(R (R Z4991 u12 12) u76 76),Z1111,Z1111⟩,⟨Z2038,Z6126,Z2038,Z2038⟩,⟨Z2847,Z7535,Z2847,Z2847⟩,(R (R Z4066 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4099 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,(R (R Z5014 u12 12) u76 76),Z1160,Z1160⟩,⟨(R Z2160 u34 34),Z6251,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u113 Z2921 113),(R (R (R Z7589 u34 34) u98 98) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4355,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1380,Z5254,Z1380,Z1380⟩,⟨(R u109 Z2319 109),(R (R Z6534 u34 34) u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3169 64)⟩,⟨⟨Z688,(R Z4623 u103 103),Z688,Z688⟩,⟨(R u29 Z1505 29),Z5505,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),Z6811,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3460⟩,⟨⟨Z992,(R (R Z4941 u12 12) u76 76),Z992,Z992⟩,⟨Z1836,(R Z5837 u103 103),Z1836,Z1836⟩,⟨Z2751,Z7307,Z2751,Z2751⟩,Z3724⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4128,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1210,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1210,Z1210⟩,⟨Z2209,Z6368,Z2209,Z2209⟩,⟨Z2991,(R (R Z7661 u88 88) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u72 Z332 72),Z4435,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1408,Z5329,Z1408,Z1408⟩,⟨(R u45 Z2336 45),(R (R Z6564 u34 34) u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4694,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1555 29),Z5580,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),(R (R Z6844 u34 34) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3528⟩,⟨⟨Z1008,(R (R Z4960 u12 12) u76 76),Z1008,Z1008⟩,⟨Z1924,(R Z5998 u104 104),Z1924,Z1924⟩,⟨Z2780,(R (R Z7357 u34 34) u98 98),Z2780,Z2780⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4175,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,(R (R Z5053 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2238,Z6426,Z2238,Z2238⟩,⟨Z3042,(R (R Z7735 u34 34) u98 98),Z3042,Z3042⟩⟩,⟨⟨(R Z483 u12 12),(R Z4524 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1441,Z5368,Z1441,Z1441⟩,⟨(R u45 Z2386 45),(R Z6614 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z920,(R (R Z4906 u12 12) u76 76),Z920,Z920⟩,⟨Z1606,Z5701,Z1606,Z1606⟩,⟨(R u113 Z2605 113),(R Z7009 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3585⟩,⟨⟨(R Z1041 u88 88),(R (R Z4978 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1984,Z6058,Z1984,Z1984⟩,⟨Z2831,Z7519,Z2831,Z2831⟩,Z3882⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4248,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1346,Z5158,Z1346,Z1346⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6466 u88 88),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7757 u34 34) u98 98),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z555,Z4565,Z555,Z555⟩,⟨(R u93 Z1488 93),Z5414,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2468 80),Z6696,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3359⟩,⟨⟨Z962,(R (R Z4923 u12 12) u76 76),Z962,Z962⟩,⟨Z1787,Z5748,Z1787,Z1787⟩,⟨(R Z2675 u124 124),Z7119,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3675⟩,⟨⟨Z1128,(R (R Z4995 u12 12) u76 76),Z1128,Z1128⟩,⟨(R Z2054 u8 8),Z6134,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2852,Z7548,Z2852,Z2852⟩,(R (R Z4074 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4082 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1144 u88 88),(R (R Z5001 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2095 45),Z6146,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u64 Z2857 64),(R Z7567 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4276,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1354,Z5186,Z1354,Z1354⟩,⟨(R u45 Z2299 45),(R Z6484 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7785,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R Z561 u76 76),Z4588,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1493 93),Z5438,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),Z6793,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3385⟩,⟨⟨Z979,(R (R (R Z4929 u12 12) u76 76) u103 103),Z979,Z979⟩,⟨(R Z1814 u103 103),(R Z5762 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2682 49),(R Z7148 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4104 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1190,(R (R Z5020 u12 12) u76 76),Z1190,Z1190⟩,⟨Z2175,(R Z6262 u104 104),Z2175,Z2175⟩,⟨Z2942,Z7612,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z289 72),Z4375,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1385,(R Z5286 u103 103),Z1385,Z1385⟩,⟨(R u109 Z2324 109),(R (R Z6544 u34 34) u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u80 Z708 80),(R Z4644 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1510 29),Z5531,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2519 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3467⟩,⟨⟨Z997,(R (R Z4948 u12 12) u76 76),Z997,Z997⟩,⟨Z1854,(R Z5907 u88 88),Z1854,Z1854⟩,⟨Z2764,Z7314,Z2764,Z2764⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4143,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1224 u8 8),(R (R Z5038 u12 12) u76 76),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2214,Z6386,Z2214,Z2214⟩,⟨(R Z2996 u124 124),(R (R Z7688 u34 34) u98 98),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4467,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1413,Z5335,Z1413,Z1413⟩,⟨(R u109 Z2357 109),Z6579,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4706,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5602,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),(R Z6947 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3546⟩,⟨⟨Z1023,(R (R Z4966 u12 12) u76 76),Z1023,Z1023⟩,⟨(R Z1949 u34 34),Z6014,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2787,Z7492,Z2787,Z2787⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4203,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1317,Z5078,Z1317,Z1317⟩,⟨(R u60 Z2248 60),Z6442,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3048 u124 124),(R (R (R Z7741 u34 34) u98 98) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z505,Z4536,Z505,Z505⟩,⟨(R (R Z1463 u76 76) u124 124),Z5375,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2398 45),(R Z6624 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3325⟩,⟨⟨Z927,(R (R Z4911 u12 12) u76 76),Z927,Z927⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5726 u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2616 113),Z7084,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2001,Z6086,Z2001,Z2001⟩,⟨(R Z2839 u103 103),(R (R Z7526 u34 34) u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4054 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4088 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1149,(R (R Z5005 u12 12) u76 76),Z1149,Z1149⟩,⟨(R u109 Z2116 109),(R (R Z6194 u34 34) u98 98),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,(R Z7572 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z233 65),Z4312,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1358,Z5203,Z1358,Z1358⟩,⟨(R u45 Z2312 45),Z6498,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7808 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4603,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5459,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),Z6799,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3427⟩,⟨⟨Z984,(R (R Z4933 u12 12) u76 76),Z984,Z984⟩,⟨Z1823,(R Z5794 u103 103),Z1823,Z1823⟩,⟨(R u113 Z2720 113),Z7209,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4114 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1197 u88 88),(R (R Z5024 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2187 u98 98),Z6282,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u60 Z2962 60),(R Z7640 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z320,(R Z4390 u103 103),Z320,Z320⟩,⟨Z1394,Z5313,Z1394,Z1394⟩,⟨Z2329,(R (R Z6552 u34 34) u98 98),Z2329,Z2329⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z747 u16 16),Z4655,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z5541,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),(R (R Z6829 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨Z1001,(R (R Z4953 u12 12) u76 76),Z1001,Z1001⟩,⟨(R (R Z1867 u98 98) u104 104),Z5974,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2772,(R Z7332 u88 88),Z2772,Z2772⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2220,Z6408,Z2220,Z2220⟩,⟨(R u60 Z3006 60),(R Z7697 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4499,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1422 60),Z5347,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2361 109),Z6590,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3273 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4718,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),Z5633,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2588 49),Z6952,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3566⟩,⟨⟨Z1030,(R (R Z4970 u12 12) u76 76),Z1030,Z1030⟩,⟨(R (R Z1973 u98 98) u104 104),Z6024,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2810,(R (R (R Z7502 u34 34) u88 88) u98 98),Z2810,Z2810⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4219,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1330,Z5110,Z1330,Z1330⟩,⟨(R u60 Z2259 60),(R Z6451 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R Z509 u76 76),Z4547,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1476 29),Z5381,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2420 109),Z6646,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3337⟩,⟨⟨Z933,(R (R Z4915 u12 12) u76 76),Z933,Z933⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5732,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2648 60),Z7089,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3620⟩,⟨⟨Z1095,(R (R Z4987 u12 12) u76 76),Z1095,Z1095⟩,⟨Z2033,Z6118,Z2033,Z2033⟩,⟨Z2844,Z7532,Z2844,Z2844⟩,(R (R Z4062 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4094 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,(R (R Z5010 u12 12) u76 76),Z1155,Z1155⟩,⟨Z2152,Z6238,Z2152,Z2152⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7582,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z265,Z4328,Z265,Z265⟩,⟨Z1369,Z5234,Z1369,Z1369⟩,⟨(R u109 Z2316 109),Z6518,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4616,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z5489,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),(R (R Z6808 u34 34) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3455⟩,⟨⟨Z989,(R (R Z4938 u12 12) u76 76),Z989,Z989⟩,⟨Z1827,(R Z5827 u103 103),Z1827,Z1827⟩,⟨Z2748,(R (R Z7252 u34 34) u98 98),Z2748,Z2748⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4119 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1203,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1203,Z1203⟩,⟨Z2204,Z6358,Z2204,Z2204⟩,⟨Z2982,(R (R (R Z7645 u34 34) u88 88) u98 98),Z2982,Z2982⟩⟩,⟨⟨(R u72 Z328 72),Z4407,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1404,Z5322,Z1404,Z1404⟩,⟨(R u45 Z2333 45),(R (R Z6560 u34 34) u98 98),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4675,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1552,(R Z5560 u103 103),Z1552,Z1552⟩,⟨(R u113 Z2549 113),(R (R Z6841 u34 34) u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3505⟩,⟨⟨Z1005,(R (R Z4957 u12 12) u76 76),Z1005,Z1005⟩,⟨(R u109 Z1905 109),(R (R Z5990 u34 34) u98 98),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,Z7348,Z2776,Z2776⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4164,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1293 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2231,Z6416,Z2231,Z2231⟩,⟨Z3037,Z7724,Z3037,Z3037⟩⟩,⟨⟨Z455,Z4519,Z455,Z455⟩,⟨(R u60 Z1431 60),Z5358,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2383 45),(R Z6604 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z894,Z4732,Z894,Z894⟩,⟨(R u93 Z1593 93),Z5659,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),(R (R Z6992 u34 34) u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3575⟩,⟨⟨(R Z1037 u88 88),(R (R Z4974 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1978,Z6046,Z1978,Z1978⟩,⟨Z2820,(R (R Z7512 u34 34) u98 98),Z2820,Z2820⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4235,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1337,Z5141,Z1337,Z1337⟩,⟨Z2279,(R Z6460 u88 88),Z2279,Z2279⟩,⟨(R u64 (R u60 Z3059 60) 64),(R (R Z7751 u34 34) u98 98),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4552,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),(R Z5392 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u64 Z2449 64),Z6680,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3353⟩,⟨⟨Z957,(R (R Z4920 u12 12) u76 76),Z957,Z957⟩,⟨Z1770,Z5743,Z1770,Z1770⟩,⟨Z2666,Z7096,Z2666,Z2666⟩,Z3651⟩,⟨⟨Z1116,(R (R Z4992 u12 12) u76 76),Z1116,Z1116⟩,⟨Z2041,Z6128,Z2041,Z2041⟩,⟨(R u64 Z2848 64),Z7536,(R u64 Z2848 64),(R u64 Z2848 64)⟩,(R (R Z4067 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4100 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1165,(R (R Z5015 u12 12) u76 76),Z1165,Z1165⟩,⟨(R Z2162 u34 34),(R (R Z6254 u34 34) u98 98),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u113 Z2927 113),(R (R Z7591 u34 34) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4356,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1381,Z5262,Z1381,Z1381⟩,⟨(R u109 Z2320 109),(R (R Z6536 u34 34) u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3183⟩,⟨⟨(R Z692 u16 16),(R Z4627 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),Z5522,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),Z6812,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3462⟩,⟨⟨Z993,(R (R Z4942 u12 12) u76 76),Z993,Z993⟩,⟨Z1837,Z5845,Z1837,Z1837⟩,⟨Z2754,(R Z7308 u88 88),Z2754,Z2754⟩,Z3733⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,⟨Z1212,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1212,Z1212⟩,⟨Z2210,Z6374,Z2210,Z2210⟩,⟨Z2992,(R (R Z7662 u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u72 Z334 72),Z4436,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1409,Z5330,Z1409,Z1409⟩,⟨(R u45 Z2337 45),(R Z6570 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3263⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4695,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1556 29),Z5586,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2555 113),(R (R Z6845 u34 34) u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3531⟩,⟨⟨Z1009,(R (R Z4961 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1940,Z6002,Z1940,Z1940⟩,⟨Z2781,(R (R Z7360 u34 34) u98 98),Z2781,Z2781⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4176,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1309,(R (R Z5056 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2241,Z6434,Z2241,Z2241⟩,⟨Z3043,(R (R Z7736 u34 34) u98 98),Z3043,Z3043⟩⟩,⟨⟨Z491,Z4527,Z491,Z491⟩,⟨Z1444,Z5371,Z1444,Z1444⟩,⟨(R u45 Z2393 45),(R Z6616 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z921,(R (R Z4907 u12 12) u76 76),Z921,Z921⟩,⟨(R u64 Z1624 64),(R Z5709 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2612 113),Z7039,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3589⟩,⟨⟨Z1042,(R (R Z4979 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1987,(R (R Z6062 u34 34) u98 98),Z1987,Z1987⟩,⟨(R Z2834 u103 103),(R (R Z7522 u34 34) u98 98),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3884⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4251,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1347,Z5163,Z1347,Z1347⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6467 u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R Z7760 u34 34) u98 98),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z557,Z4575,Z557,Z557⟩,⟨(R u93 Z1489 93),Z5417,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2474 80),Z6704,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3373⟩,⟨⟨Z967,(R (R Z4924 u12 12) u76 76),Z967,Z967⟩,⟨Z1788,Z5749,Z1788,Z1788⟩,⟨(R Z2676 u124 124),(R Z7120 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3680⟩,⟨⟨Z1139,(R (R Z4996 u12 12) u76 76),Z1139,Z1139⟩,⟨(R Z2055 u8 8),Z6136,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2853,Z7550,Z2853,Z2853⟩,(R (R Z4075 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23484 ok23484)
