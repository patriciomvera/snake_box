import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37870 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139104127525053) (lf 882786896194338836) (lf 548869)) (node (lf 15033680028) (lf 107213927022636) (lf 15033680028) (lf 15033680028)) (node (lf 1564735) (lf 11274879016) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 828752501791981604) (lf 16980386013) (lf 16980386013))) (node (node (lf 1140924421) (lf 3359007) (lf 11006509092) (lf 1140924421)) (node (lf 57728185999369) (lf 13690830915) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 9371954891426951331886) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 1130533262130511942) (lf 6778560549) (lf 6778560549))) (node (node (lf 96216999387271) (lf 3342673) (lf 14496235600) (lf 96216999387271)) (node (lf 3691421747) (lf 7527082309176361648144) (lf 3691421747) (lf 3691421747)) (node (lf 62127843385361) (lf 1135019264605519936) (lf 62127843385361) (lf 62127843385361)) (node (lf 68726792233005) (lf 7231952413996934955016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447049751) (lf 107212047974416) (lf 8707908146763358076998) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 9298077833243826683932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 10402988040) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175169768) (lf 7969822179145682452492) (lf 16175169768) (lf 16175169768)))) (node (node (node (lf 1597587) (lf 8523849793) (lf 90170020102166) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 819754099167117364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 7822230229749414133804) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 12349300792) (lf 1843423) (lf 1843423))) (node (node (lf 11476770955) (lf 3309863) (lf 8560181053094384680996) (lf 11476770955)) (node (lf 1044936279962452104) (lf 1144031966183538774) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1925323) (lf 7822338320538517733428) (lf 1925323) (lf 1925323)) (node (lf 7047274535) (lf 8707493781512778776584) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 3408225) (lf 7305793459875714990136) (lf 44531361898505)) (node (lf 64324987412517) (lf 117657408552976) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 16912449600) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167116) (lf 891787498379329544) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3825393673) (lf 810733699330375708) (lf 3825393673) (lf 3825393673)) (node (lf 101717107974313) (lf 783713200876404766) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288983) (lf 1130481581190922252) (lf 6510288983) (lf 6510288983)) (node (lf 13724904574675183108148) (lf 8707836057283482812428) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 7231952421693516349462) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 112155286855744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 112161729380396) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 16375832692) (lf 843877) (lf 843877))) (node (node (lf 95117487743115) (lf 3391803) (lf 8707745999584586399782) (lf 95117487743115)) (node (lf 11068532857727317475340) (lf 1135039060579942512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939107644646129676) (lf 100060390490166) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15503777959) (lf 7231799291609604079624) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 3285391) (lf 1044936275599687736) (lf 14161191059)) (node (lf 134702591025301) (lf 7527046286976412385308) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237829) (lf 123158993305676) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192090799) (lf 8707908112678497615880) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302683) (lf 1144000075715338268) (lf 1302683) (lf 1302683)) (node (lf 1548467) (lf 963857187447832606) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 85221681266702) (lf 778315) (lf 778315)) (node (lf 69826975260759) (lf 101164599672846) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 2617434119) (lf 3440913) (lf 1044917583902015510) (lf 2617434119)) (node (lf 127005875298439) (lf 112163272884296) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503909063) (lf 1008901980485582894) (lf 15503909063) (lf 15503909063)) (node (lf 1990891) (lf 1130512371275055172) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980976582794) (lf 3211591) (lf 130854232637496) (lf 7527046286980976582794)) (node (lf 11142328850567594852390) (lf 7822122127965194256400) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040681615) (lf 8855401025763917086774) (lf 16040681615) (lf 16040681615)) (node (lf 131957033582760) (lf 747672310303211528) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 117108525670533) (lf 3391869) (lf 1071964470836330564) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 100066027552796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 9298239994716249522262) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946281) (lf 6789140486433576091660) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551816850382935736334) (lf 1144001175226966046) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 9297933724652820332584) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 1130494776001740822) (lf 2056395) (lf 2056395)) (node (lf 1144050111280365750) (lf 7231871355800711905300) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1138821) (lf 1139548160517701820) (lf 8781532965983954173972) (lf 1138821)) (node (lf 1335331) (lf 1008900880973979692) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 8855392010868080934952) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 16845684774) (lf 14832803997) (lf 14832803997))) (node (node (lf 4899282953) (lf 3490079) (lf 130852890460196) (lf 4899282953)) (node (lf 101716168335497) (lf 1144026463994478659) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333810761) (lf 819754092523339828) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 127553751547984) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745239183) (lf 3539285) (lf 16375513168) (lf 11745239183)) (node (lf 12282405043) (lf 100065222246416) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078722576) (lf 1080980466318344256) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057873069) (lf 8560117987306438590472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488007) (lf 1080943082922860560) (lf 1098997064119550032) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 116558702215196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1130511267736879112) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 882782498147827724) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409359877) (lf 8389533793) (lf 8781388851895389683734) (lf 1409359877)) (node (lf 95119098552453) (lf 1008905279020490804) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 9371756731943835041836) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587351) (lf 13288824902) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624500363) (lf 3440941) (lf 8707908128071660404772) (lf 13624500363)) (node (lf 7181017131) (lf 15033720928) (lf 7181017131) (lf 7181017131)) (node (lf 44535388921869) (lf 116560312827956) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798663) (lf 5534689829625983565832) (lf 7986798663) (lf 7986798663))) (node (node (lf 1225023080250851336) (lf 3514795) (lf 8707746009480191049784) (lf 1225023080250851336)) (node (lf 64324987297813) (lf 139647641436176) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 13690830920) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298226494919463764140) (lf 8781541966586139164680) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5972860937) (lf 85766739353628) (lf 5972860937) (lf 5972860937)) (node (lf 101717040857256) (lf 7822230222052832739358) (lf 101717040857256) (lf 101717040857256)) (node (lf 5973385289) (lf 10403020812) (lf 5973385289) (lf 5973385289)) (node (lf 134706483601589) (lf 82472901722126) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 8560117995003019984918) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 131948912074816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 117659287601196) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 882806692436803640) (lf 942183) (lf 942183))) (node (node (lf 95117487743109) (lf 3375425) (lf 1062940778772955174) (lf 95117487743109)) (node (lf 130303739125901) (lf 16912449571) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 1008906378532094006) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960349040712) (lf 8559964864919107715080) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 9002983986652628320312) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 9297933718055750565916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307415701) (lf 139651667968076) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114734831) (lf 9003074032256896827400) (lf 17114734831) (lf 17114734831))) (node (node (lf 10478020865789331144716) (lf 86865915412510) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564851) (lf 7896161313535881281566) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 1130494775867523092) (lf 1827037) (lf 1827037)) (node (lf 13798732086116386390070) (lf 7969822180245194080270) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 10134560903) (lf 3375385) (lf 91270471270436) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 131948912115779) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 918829986596061230) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 972885279906660420) (lf 1990819) (lf 1990819))) (node (node (lf 25839664226315) (lf 3375433) (lf 13153992772) (lf 25839664226315)) (node (lf 96218744414351) (lf 8264852992934283558928) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783528134) (lf 123157516910646) (lf 130856783528134) (lf 130856783528134)) (node (lf 7181262891) (lf 8781397851398063046664) (lf 7181262891) (lf 7181262891))) (node (node (lf 954848892909928580) (lf 3359103) (lf 8707836088069808390212) (lf 954848892909928580)) (node (lf 135802102669491) (lf 963856087936139292) (lf 135802102669491) (lf 135802102669491)) (node (lf 103366625961301253300994070) (lf 9372081014206750490710) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129856913489) (lf 8781388846397831544844) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546511) (lf 810740302842593320) (lf 10671546511) (lf 10671546511)) (node (lf 4094074925) (lf 7822230227550390878248) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 1130504671606538262) (lf 6510321749) (lf 6510321749)) (node (lf 9372058511608756486326) (lf 9932767252) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 8560181044298291658772) (lf 1138823)) (node (lf 417827) (lf 1135014320024813612) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 9371954888128416448552) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 1130512369261789222) (lf 1826911) (lf 1826911))) (node (node (lf 756683911430455428) (lf 3227941) (lf 7305739405685070168100) (lf 756683911430455428)) (node (lf 128105521160357) (lf 14227767363) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877828) (lf 98960878862388) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 1130531064315183192) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 3473751) (lf 130856380121176) (lf 96217938911367)) (node (lf 16308953267) (lf 1080943082922835984) (lf 16308953267) (lf 16308953267)) (node (lf 5839151123) (lf 1080981565829988416) (lf 5839151123) (lf 5839151123)) (node (lf 132507057823949) (lf 7305793433487435923464) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 819742003734659206) (lf 1134986279256612880) (lf 1071986461069115472) (lf 819742003734659206)) (node (lf 35737953558569) (lf 9371909845535072895004) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076770979996205891734) (lf 137997836746760) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880243) (lf 891789697402585100) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 1729450434148171840) (lf 101165136543766) (lf 2483134469)) (node (lf 125905424130181) (lf 100060054945846) (lf 125905424130181) (lf 125905424130181)) (node (lf 680003) (lf 963864884029161516) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 14496784472) (lf 17114587295) (lf 17114587295))) (node (node (lf 42332338626571) (lf 3195187) (lf 108862791794726) (lf 42332338626571)) (node (lf 11745452171) (lf 1135030264486920288) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 9371909858729212428340) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 7305577260705321746440) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956873) (lf 3211625) (lf 891813886658396216) (lf 9731956873)) (node (lf 134702591025331) (lf 8264852999531353325596) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 15033172040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438324271) (lf 1044909887320621064) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1261056275651919880) (lf 954852741669879836) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 499755) (lf 7527091324072197799966) (lf 499755) (lf 499755)) (node (lf 14564376788) (lf 1130512367516958732) (lf 14564376788) (lf 14564376788)) (node (lf 134705544077493) (lf 7231862345302922264590) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1105927) (lf 3293449) (lf 882787995705966614) (lf 1105927)) (node (lf 96218610196615) (lf 548928) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026932878448541828) (lf 138550008840236) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925349) (lf 138001057972280) (lf 1925349) (lf 1925349))) (node (node (lf 112711552868493) (lf 3506497) (lf 8781695105466144456742) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 17046986878) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464516) (lf 7896125297933001785398) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13282160193960348811304) (lf 7969732104954111623176) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3557007381) (lf 3228023) (lf 7969885260326791331908) (lf 3557007381)) (node (lf 9002857885867424645268) (lf 810733699129049116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 9371954912317672259668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773485231) (lf 6789068428839538032652) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85837127663780156267462668) (lf 954849988058832926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 9371909846634584522782) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 1130504671472320532) (lf 1810587) (lf 1810587)) (node (lf 140204310421719) (lf 82473304375316) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 7969741127546529169444) (lf 11208351879)) (node (lf 22542605918217) (lf 138546787188803) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852103) (lf 9371864819434403758126) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852597349) (lf 1130533261996294212) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603750407) (lf 3490121) (lf 130855037943876) (lf 25840603750407)) (node (lf 131403384938639) (lf 92368640737296) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783495310) (lf 139650191573046) (lf 130856783495310) (lf 130856783495310)) (node (lf 16040943819) (lf 108860778528776) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087519248516) (lf 98966985793588) (lf 9076843027138708570180) (lf 954862087519248516)) (node (lf 135802102669479) (lf 1144000075715313692) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 138554572243056) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584194641) (lf 107761535320076) (lf 7584194641) (lf 7584194641))) (node (node (lf 14966841503) (lf 918826693899681832) (lf 14966841503) (lf 14966841503)) (node (lf 8389107757) (lf 8264961092519480180776) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 137998776270870) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 7231952420594004721684) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204363) (lf 1148555359906676926) (lf 1062930883168305172) (lf 1204363)) (node (lf 1466531) (lf 107214061240366) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 139649252048936) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 1071947981182058534) (lf 8523604055) (lf 8523604055))) (node (node (lf 92368641532036) (lf 3162407) (lf 8560172045895129923620) (lf 92368641532036)) (node (lf 1044936279962468516) (lf 14362632278) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 12080119860) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 6789032397843495747592) (lf 1892455) (lf 1892455))) (node (node (lf 6420178585566483398790) (lf 3440987) (lf 135255500439656) (lf 6420178585566483398790)) (node (lf 31339638579237) (lf 963849490866438160) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 15033172032) (lf 16309215443) (lf 16309215443)) (node (lf 132507057627309) (lf 8707745983091911983112) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870386419851398) (lf 756694358065217564) (lf 9003074085033454960744) (lf 963870386419851398)) (node (lf 4362543157) (lf 138548935098396) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348821) (lf 1130533257969762312) (lf 53332287348821) (lf 53332287348821)) (node (lf 64329148440629) (lf 972854491232206860) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 4630814725) (lf 3227907) (lf 118757322850326) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 12214362166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 918828887084433452) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 15838961772) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 3359031) (lf 135251071254566) (lf 42333143965709)) (node (lf 24741897609229) (lf 16107462768) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 131953475846196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 8707529810309797806088) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 3342697) (lf 8781541992974418231352) (lf 1543675923)) (node (lf 103916265447573) (lf 7527028272577902870556) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771155) (lf 8265096220299510841420) (lf 134704738771155) (lf 134704738771155)) (node (lf 13503584177088541573166) (lf 1107960283043332104) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 237595) (lf 10940022812) (lf 237595) (lf 237595)) (node (lf 1007679) (lf 963857187447767070) (lf 1007679) (lf 1007679)) (node (lf 761939) (lf 1130538755796418572) (lf 761939) (lf 761939)) (node (lf 1103514964915290292) (lf 8781388847497343172622) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4764803079) (lf 3211535) (lf 891795194960723990) (lf 4764803079)) (node (lf 127004935774343) (lf 139648916504640) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027736550504451858498) (lf 100067235512366) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925351) (lf 1130533261190987832) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3195205) (lf 12348686392) (lf 112711552966797)) (node (lf 1433647) (lf 1144052856904466556) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 9371864823832450269238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957033582820) (lf 91268592222216) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 99516339626131) (lf 3449251) (lf 9076689904751377694788) (lf 99516339626131)) (node (lf 65424767508519) (lf 7896017197248293535772) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 123159664394326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16040911023) (lf 6789077436038792790028) (lf 16040911023) (lf 16040911023))) (node (node (lf 14832345229) (lf 10603749406) (lf 14832345229) (lf 14832345229)) (node (lf 2056363) (lf 139648580960286) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 1130522263658627092) (lf 1826971) (lf 1826971)) (node (lf 140204310323383) (lf 7969669061156398088212) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13356032135) (lf 3440925) (lf 9076545771971115532324) (lf 13356032135)) (node (lf 57727112241161) (lf 1008918473160097827) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 8265105211006091182126) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693637) (lf 138001997496390) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448981879765196806) (lf 3457357) (lf 118760544075846) (lf 9961448981879765196806)) (node (lf 1071961176664260750) (lf 783705504295010320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388905489) (lf 954875276826345536) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727060930637) (lf 129751499767816) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080563207) (lf 810737552788455440) (lf 1098987168514834502) (lf 2080563207)) (node (lf 135801968418967) (lf 7822338307344378200092) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881943) (lf 698136016694919176) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507124990184) (lf 134149814779916) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 15100797073) (lf 1144006675268616232) (lf 15100797073) (lf 15100797073)) (node (lf 16980091061) (lf 1080956277062369320) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1130538756467507222) (lf 6241755165) (lf 6241755165)) (node (lf 8389566573) (lf 8560117993903508357140) (lf 8389566573) (lf 8389566573)))))) (node (node (node (node (node (lf 90119) (lf 1139548161054703836) (lf 7969876226739257507860) (lf 90119)) (node (lf 123155906789520) (lf 918828892922937388) (lf 123155906789520) (lf 123155906789520)) (node (lf 4362592311) (lf 7822338313941447966760) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 1130504672546062372) (lf 15101304989) (lf 15101304989))) (node (node (lf 2751602697) (lf 3408159) (lf 118758262374436) (lf 2751602697)) (node (lf 101716168335525) (lf 13691805772) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745221) (lf 131953073193006) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 1130537660177088582) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956871) (lf 3375445) (lf 15570108496) (lf 9731956871)) (node (lf 3557187603) (lf 7822230214356251344912) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192721) (lf 1144026463994478656) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016382146554406048989228) (lf 7305739390291907379208) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 100615985488019) (lf 954842291477438480) (lf 9003056051943247773766) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 9371864809538799108124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 16845438984) (lf 118211661586583) (lf 118211661586583)) (node (lf 1990771) (lf 8707691942095406694412) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7158066364012550996100) (lf 8523751521) (lf 7231862349700968775702) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 98966985769012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019320927797406) (lf 7896017206044386557996) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114603743) (lf 16845832248) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624254603) (lf 3326247) (lf 8707755005684329529380) (lf 13624254603)) (node (lf 1400875) (lf 1080987066810892384) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 8265060178308352278580) (lf 1663115) (lf 1663115)) (node (lf 7986864231) (lf 78074452492296) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361882121) (lf 3440993) (lf 882806687403638840) (lf 44531361882121)) (node (lf 31339638464533) (lf 123154966773776) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610195) (lf 17046683712) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298240007368016167084) (lf 7969885227341442498568) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5972877321) (lf 89620667170844) (lf 5972877321) (lf 5972877321)) (node (lf 101717040857256) (lf 7895990176750040891422) (lf 101717040857256) (lf 101717040857256)) (node (lf 5973401673) (lf 1130484879725854732) (lf 5973401673) (lf 5973401673)) (node (lf 13724936101521842143284) (lf 6051198666989325418510) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 7305739397988488773654) (lf 10000375941)) (node (lf 1368103) (lf 116553870237760) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 9298077842039919706156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 16846323828) (lf 876645) (lf 876645))) (node (node (lf 112709673787531) (lf 3473723) (lf 9076680881059448520742) (lf 112709673787531)) (node (lf 11068532865973856059404) (lf 1144046257687216240) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114897932) (lf 918834384642506806) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266164902) (lf 7305586267904576503816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 3309935) (lf 1062950674377605176) (lf 12013723795)) (node (lf 134702859460757) (lf 7895981168451274506268) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007239381) (lf 9371954907919625748556) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203907735783) (lf 9003056017858387312648) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269907) (lf 783715955963707422) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 10603790366) (lf 1548459) (lf 1548459)) (node (lf 1007711) (lf 137998239399950) (lf 1007711) (lf 1007711)) (node (lf 69826975162423) (lf 107761669537806) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 4764917767) (lf 3457297) (lf 1062931982679932950) (lf 4764917767)) (node (lf 6715398561535624495238) (lf 116553870278723) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036103) (lf 1080959575597252654) (lf 14430036103) (lf 14430036103)) (node (lf 1925315) (lf 107762542051396) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980775231620) (lf 3227975) (lf 134152767569976) (lf 7527046286980775231620)) (node (lf 11142328842320922066958) (lf 85771570872336) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040845511) (lf 117659958689846) (lf 16040845511) (lf 16040845511)) (node (lf 131957033566376) (lf 7969741112153366380552) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 117110136348821) (lf 3416479) (lf 1098986069003206724) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 85766739329052) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 9372026971011221946454) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584211053) (lf 7231862344203410636812) (lf 7584211053) (lf 7584211053))) (node (node (lf 10551960965571011592206) (lf 1144021518340046878) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 95668786282536) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 10403102742) (lf 1663131) (lf 1663131)) (node (lf 1144050111280234678) (lf 101165002326036) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1204357) (lf 9335178535360133824700) (lf 9076680871163843870740) (lf 1204357)) (node (lf 303139) (lf 1080971124496269356) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 116559507521576) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1130504672680280102) (lf 16980353229) (lf 16980353229))) (node (node (lf 79791760605864921497911300) (lf 3522847) (lf 134151425392676) (lf 79791760605864921497911300)) (node (lf 128105521160359) (lf 1080980469741125716) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852041) (lf 7527091336166825705524) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 138004279394384) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911371) (lf 3359063) (lf 16509747280) (lf 96217938911371)) (node (lf 12148170899) (lf 79169669562384) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 14227767360) (lf 1728595) (lf 1728595)) (node (lf 139104127639757) (lf 8781478916191355863048) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171532423) (lf 10939924496) (lf 1062977062656868432) (lf 118208171532423)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 891797947497889800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662547) (lf 7969876222341210996748) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483101701) (lf 8389533761) (lf 91269531746326) (lf 2483101701)) (node (lf 125905692598437) (lf 12080930868) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 100067101294636) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 16845946950) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 9003056033251550101540) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 15033172035) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 9298113875234985246772) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798631) (lf 81372987424776) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225023080250834952) (lf 3195235) (lf 8781532985775163473976) (lf 1225023080250834952)) (node (lf 93089501971846011145191444) (lf 6420178592157042720796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 14227767368) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007367613317292) (lf 9002902895471056437256) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5973155861) (lf 107212853280796) (lf 5973155861) (lf 5973155861)) (node (lf 12416630952) (lf 7896017198347805163550) (lf 12416630952) (lf 12416630952)) (node (lf 6510288969) (lf 16845471756) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 6125057700878335901710) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 8781478923887937257494) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 131954482479168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 123156845821996) (lf 117111747289221) (lf 117111747289221)) (node (lf 942187) (lf 1130511270958104632) (lf 942187) (lf 942187))) (node (node (lf 112709673787525) (lf 3408193) (lf 1071947978161913894) (lf 112709673787525)) (node (lf 130303739076749) (lf 16912769148) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 12214337590) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282160193960349040680) (lf 6125057697579801018376) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1220629) (lf 3309941) (lf 9076770962947600744504) (lf 1220629)) (node (lf 9002857885867424759956) (lf 7527055294175667142684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771093) (lf 117661971955796) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203907735727) (lf 6051171644292049518604) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10478164980977407000588) (lf 89620801454110) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564843) (lf 116558836432926) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 10403086356) (lf 1810643) (lf 1810643)) (node (lf 13798732086116386258998) (lf 8560181040999756775438) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 6789149506826970382372) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 1335368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 11677532206) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 1130522266879852612) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204103) (lf 3408201) (lf 118760409858116) (lf 17043571204103)) (node (lf 131403384971407) (lf 86871082516496) (lf 131403384971407) (lf 131403384971407)) (node (lf 122059348295822) (lf 9371954895824997842998) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040960235) (lf 9002758780282980319240) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519248530) (lf 3383707) (lf 9002983993249698086980) (lf 954862087519248530)) (node (lf 105015777091735) (lf 1080949679992602652) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 131956428636256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584211025) (lf 9076536751577721241612) (lf 7584211025) (lf 7584211025))) (node (node (lf 12819095703) (lf 92369916002344) (lf 12819095703) (lf 12819095703)) (node (lf 4094074909) (lf 8264952085320225423400) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1130511268676403222) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 118757188632596) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204359) (lf 1148555360443678942) (lf 8707754996888236507156) (lf 1204359)) (node (lf 1351843) (lf 1144008874291871788) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 131952670539816) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 91269867634726) (lf 6510338135) (lf 6510338135))) (node (node (lf 79174032212100) (lf 3260709) (lf 8560118002699601379364) (lf 79174032212100)) (node (lf 128104447385737) (lf 1135023662652096579) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 918833285130879028) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 1130533264412213352) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480967) (lf 3539287) (lf 129757942218856) (lf 10671480967)) (node (lf 16308920467) (lf 9664200720) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 14362001472) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823917) (lf 882780299124572168) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963857191810515078) (lf 1144003925214478352) (lf 1099008059235991632) (lf 963857191810515078)) (node (lf 4362543159) (lf 123155772080156) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061472918) (lf 1130522262853320712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 7969885229540465754124) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 107762206408726) (lf 4630618117)) (node (lf 99517413499013) (lf 100066497462326) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 1080958476085624876) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 16846094424) (lf 1843297) (lf 1843297))) (node (node (lf 24740957888523) (lf 3391797) (lf 11140726822) (lf 24740957888523)) (node (lf 15772016811) (lf 1144037459110920259) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 123157382692916) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 666607517010395144) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940489) (lf 3228009) (lf 7969885253729721565240) (lf 9731940489)) (node (lf 134702322573477) (lf 86871887822876) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974708232082422267924) (lf 16107044936) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826438291503) (lf 1062924286098538504) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1261056277933637652) (lf 954848888547205148) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1007677) (lf 8264961087021922041886) (lf 1007677) (lf 1007677)) (node (lf 15034163414) (lf 85221547048972) (lf 15034163414) (lf 15034163414)) (node (lf 1135041812513980628) (lf 7305649321597894688782) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 7969876227838769135638) (lf 1006706695)) (node (lf 127005338443943) (lf 1597504) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026937276495052932) (lf 139649520484396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 1130522266074546232) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049477) (lf 3522881) (lf 9003056034351061729318) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 17046683715) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 990904631520952460) (lf 8265060179407863906358) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13282160193960214593576) (lf 8560027915313891016712) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5704491029) (lf 3252619) (lf 8560181070686570725444) (lf 5704491029)) (node (lf 1499191) (lf 810733699665920028) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 131955623329876) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16040943791) (lf 7231790286609372577804) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312397) (lf 1008893184392585246) (lf 10537312397) (lf 10537312397)) (node (lf 1466523) (lf 123155906297886) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 1130511268542185492) (lf 1827027) (lf 1827027)) (node (lf 140204310421687) (lf 6789077440436839301140) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 8560036937906308562980) (lf 13355835527)) (node (lf 57727112241189) (lf 139646433034307) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 7896161322331974303790) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 1130537660042870852) (lf 7047258181) (lf 7047258181))) (node (node (lf 81604190059559036492267526) (lf 3539273) (lf 134153572876356) (lf 81604190059559036492267526)) (node (lf 855780147877691534) (lf 6641602564839673528336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071978770662473870) (lf 112155286896704) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040943787) (lf 9127460872) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 10939334723) (lf 972886377069412422) (lf 1237015)) (node (lf 135802102669463) (lf 918820090991411228) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 139654083887216) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584161873) (lf 108861046964236) (lf 7584161873) (lf 7584161873))) (node (node (lf 8191210140077751713934) (lf 954855490918711336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107741) (lf 8855256902879259574312) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1044920335768289302) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 7305739396888977145876) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335435) (lf 9408965512754617893054) (lf 8560262109091584475156) (lf 1335435)) (node (lf 1351717) (lf 11678277678) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 7895990184446622285868) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 1130534359494672422) (lf 6376054815) (lf 6376054815))) (node (node (lf 1006739467) (lf 3211559) (lf 8707745998485074772004) (lf 1006739467)) (node (lf 1044928033423917192) (lf 14362001475) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679563) (lf 1144013269854847028) (lf 1679563) (lf 1679563)) (node (lf 7449944167) (lf 7231754255613330292744) (lf 7449944167) (lf 7449944167))) (node (node (lf 1187857) (lf 3539291) (lf 130857722298476) (lf 1187857)) (node (lf 31339638579221) (lf 9664266256) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 1144037459110920256) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590605) (lf 8781532959386884407304) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675913) (lf 774708756574732316) (lf 1543675913) (lf 1543675913)) (node (lf 3825639465) (lf 139648446742556) (lf 3825639465) (lf 3825639465)) (node (lf 48934106603593) (lf 1130537656016338952) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329169461) (lf 1044912086343876620) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 9463472261) (lf 3293443) (lf 127553416003606) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 13087719478) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 11543314476) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 16846258284) (lf 15101321433) (lf 15101321433))) (node (node (lf 42334217707533) (lf 3424567) (lf 7231952430489609371686) (lf 42334217707533)) (node (lf 59926403915789) (lf 16107044931) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 9298239976024551850036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 6124994647185017716744) (lf 16040911015) (lf 16040911015))) (node (node (lf 82814444134824463330082835) (lf 3195245) (lf 9002902921859335503928) (lf 82814444134824463330082835)) (node (lf 134702859493557) (lf 7822176177757792567324) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307530389) (lf 116561923440716) (lf 119311307530389) (lf 119311307530389)) (node (lf 13503584177088541540398) (lf 8560262102494514708488) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 253979) (lf 10469531676) (lf 253979) (lf 253979)) (node (lf 417835) (lf 1080950779504230430) (lf 417835) (lf 417835)) (node (lf 761931) (lf 747682759824424974) (lf 761931) (lf 761931)) (node (lf 9298262528114529304756) (lf 9002749776382260445198) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1543626759) (lf 3244303) (lf 8560181045397803286550) (lf 1543626759)) (node (lf 100617059360903) (lf 139646432993344) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736542807803314182) (lf 9371765740242601426990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990887) (lf 1098979474550980664) (lf 1990887) (lf 1990887))) (node (node (lf 6346382602072256233604) (lf 3293509) (lf 118759604551736) (lf 6346382602072256233604)) (node (lf 25841409253391) (lf 6198808649475800924176) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097415308) (lf 7896161326730020814902) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080992019110461608) (lf 6789149491433807593480) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 117108525670547) (lf 3187075) (lf 972885277557784644) (lf 117108525670547)) (node (lf 65424767508503) (lf 98966515908636) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834291348) (lf 9298167937122211463254) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114718383) (lf 675616915288408076) (lf 17114718383) (lf 17114718383))) (node (node (lf 103914386137229) (lf 13087522846) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056347) (lf 7527046293573482151976) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 1130533258775068692) (lf 1728715) (lf 1728715)) (node (lf 140204310192311) (lf 90169885884436) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1122313) (lf 3473693) (lf 101166076067876) (lf 1122313)) (node (lf 31338833158153) (lf 1008918473160097859) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 117659421818926) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 1130522267014070342) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3539277) (lf 127556637229126) (lf 87420906365067)) (node (lf 1071961176664227982) (lf 95667175669776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192781) (lf 963882476215304256) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930605) (lf 130851011411976) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3691241495) (lf 89619861864464) (lf 1107994367903793222) (lf 3691241495)) (node (lf 135802505322663) (lf 7896125283639350624284) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 1130484879457419272) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507124990184) (lf 7231952416195958210572) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 15100780689) (lf 810742501865848876) (lf 15100780689) (lf 15100780689)) (node (lf 12684992669) (lf 11274813480) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 747687708499165220) (lf 8389369885) (lf 8389369885)) (node (lf 114852565098911132447113276) (lf 8781478922788425629716) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1139548161054703804) (lf 8560172037099036901396) (lf 77978150488493595035746308)) (node (lf 15033680016) (lf 918841537910636588) (lf 15033680016) (lf 15033680016)) (node (lf 4362592303) (lf 112161460944936) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 1130537657895387172) (lf 14832804045) (lf 14832804045))) (node (node (lf 4899086345) (lf 3440927) (lf 127554355527716) (lf 4899086345)) (node (lf 92919941079177) (lf 1135019269370642508) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166948361) (lf 138550143057966) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 1130538759688732742) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938927759) (lf 3391829) (lf 15838576720) (lf 96217938927759)) (node (lf 7717953587) (lf 98965710602256) (lf 7717953587) (lf 7717953587)) (node (lf 12396716465226405969936) (lf 963886874261880896) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104396091627) (lf 828737103596027912) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118208171532435) (lf 1008895936393117712) (lf 1044953867785797712) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 8265096193911231774748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 1130504670667014152) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 9076626823570268815372) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1089541) (lf 8523751489) (lf 7305649325995941199894) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 107214463893556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592313) (lf 98967589650476) (lf 4362592313) (lf 4362592313)) (node (lf 15101321375) (lf 13154607172) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476787339) (lf 3375405) (lf 9002902910864219226148) (lf 11476787339)) (node (lf 3154485291) (lf 1080987063388209219) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 112162266251316) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 639585919246123016) (lf 7449927751) (lf 7449927751))) (node (node (lf 1224988445433233416) (lf 3473761) (lf 7969876246530466807864) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 131951059927056) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672078421) (lf 1144052852273938496) (lf 64327672078421) (lf 64327672078421)) (node (lf 8855504637150434525356) (lf 8560181037701221892104) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5973155863) (lf 85766403784732) (lf 5973155863) (lf 5973155863)) (node (lf 101717040857256) (lf 95668115193886) (lf 101717040857256) (lf 101717040857256)) (node (lf 53332287332425) (lf 747682759690207244) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576213) (lf 81373390077966) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 828744800177422358) (lf 11074117765)) (node (lf 30239724216359) (lf 123151745310784) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 116559775957036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 16510050422) (lf 942181) (lf 942181))) (node (node (lf 95118293049483) (lf 3506491) (lf 8560181054193896308774) (lf 95118293049483)) (node (lf 11068532865973856010252) (lf 1144046255204073539) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886871749) (lf 954863182198341686) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 675614716265152520) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3482023) (lf 1098979471933440056) (lf 14161207443)) (node (lf 134702322458773) (lf 8264916049926136627228) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237781) (lf 131955086458956) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175194343) (lf 9076842994153359736840) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269899) (lf 819741998096760862) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 7896125284738862252062) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 1130485979774369812) (lf 680011) (lf 680011)) (node (lf 69826975031351) (lf 9530114062) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4765048839) (lf 3522833) (lf 8560262110191096102934) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 116561319460936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503777927) (lf 11677466670) (lf 15503777927) (lf 15503777927)) (node (lf 1925283) (lf 138001863278660) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980976582788) (lf 3293511) (lf 135252279214136) (lf 7527046286980976582788)) (node (lf 11142328850567594852366) (lf 6715326490739862650896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14966907023) (lf 9298122883533751631926) (lf 14966907023) (lf 14966907023)) (node (lf 1925227) (lf 8560036922513145774088) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283269) (lf 3506557) (lf 1107993268392165444) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 918820090991345692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 138552827412566) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856946257) (lf 7305649320498383061004) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960982613777399830) (lf 774711505823563816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 6715425583125804515368) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 16845553686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1112522164304265398) (lf 107762072190996) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 891794095449096212) (lf 1335429)) (node (lf 319523) (lf 11544059948) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 117659019165736) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 1130511269750145062) (lf 14832738461) (lf 14832738461))) (node (node (lf 92918464454791) (lf 3178789) (lf 135250937036836) (lf 92918464454791)) (node (lf 128104447402121) (lf 1080980466318344259) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 7896026217641687826484) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 138004547862608) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480971) (lf 3408215) (lf 127557845188696) (lf 10671480971)) (node (lf 16308936883) (lf 918813493921579024) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 1144030862041055296) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 9002839845076273135624) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782210711) (lf 9664225296) (lf 1099005860212703312) (lf 118209782210711)) (node (lf 35737953558581) (lf 117658213859356) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 1130512367248523272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662515) (lf 8560172032700990390284) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630585349) (lf 8389402689) (lf 6789149499130388987926) (lf 4630585349)) (node (lf 99517145063557) (lf 12080144436) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 918828887084367916) (lf 581699) (lf 581699)) (node (lf 2089183) (lf 1269840) (lf 2089183) (lf 2089183))) (node (node (lf 1155085) (lf 3359023) (lf 101166210285606) (lf 1155085)) (node (lf 11611234443) (lf 15033983072) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140421) (lf 9371900851529957670964) (lf 51132727140421) (lf 51132727140421)) (node (lf 6912794663) (lf 6789068426640514777096) (lf 6912794663) (lf 6912794663))) (node (node (lf 79724190736521) (lf 3309923) (lf 9002893914660080746552) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 6715326497336932417564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 14362001480) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1957999) (lf 9076689871766028861448) (lf 1957999) (lf 1957999))) (node (node (lf 5973155849) (lf 918823944650850332) (lf 5973155849) (lf 5973155849)) (node (lf 12416614568) (lf 98966650126366) (lf 12416614568) (lf 12416614568)) (node (lf 123709622509781) (lf 1130504670935449612) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461493) (lf 90169483231246) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221798021) (lf 3178761) (lf 9076626829067826954262) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 524323) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276964839618) (lf 9371954890327439704108) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 106994141370981130044981282) (lf 1130512370469748792) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293082253) (lf 3440961) (lf 8560262118987189125158) (lf 95118293082253)) (node (lf 846771849111306380) (lf 16912449603) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 1144014369366474806) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807456308923179341512744) (lf 90169080578056) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1946329107) (lf 3342709) (lf 8781695115361749106744) (lf 1946329107)) (node (lf 9002839869819446395028) (lf 7895990175650529263644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 9371909876321398472788) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194287) (lf 78074720927756) (lf 16175194287) (lf 16175194287))) (node (node (lf 10478164998020038606868) (lf 86866250981406) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564827) (lf 8265105202209998159902) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 16845537300) (lf 1810635) (lf 1810635)) (node (lf 13798700558169410289718) (lf 1062927584633421838) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 7231871364596804927524) (lf 13355786375)) (node (lf 1384489) (lf 589891) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 8265060175009817395246) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 1044942876092203076) (lf 1876069) (lf 1876069))) (node (node (lf 25840603766799) (lf 3424585) (lf 127556503011396) (lf 25840603766799)) (node (lf 105015105872015) (lf 6346436645261274316816) (lf 105015105872015) (lf 105015105872015)) (node (lf 130855441318030) (lf 131953610063926) (lf 130855441318030) (lf 130855441318030)) (node (lf 15906726091) (lf 101164197019656) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087049461892) (lf 3506559) (lf 8707908145663846449220) (lf 954862087049461892)) (node (lf 135802505339063) (lf 10469507100) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511405016791359471638) (lf 138553498501216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584194665) (lf 91268860657676) (lf 7584194665) (lf 7584194665))) (node (node (lf 14966579351) (lf 92369916067880) (lf 14966579351) (lf 14966579351)) (node (lf 8389107765) (lf 98967321215016) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1130512368188047382) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 127553281785876) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335431) (lf 1148555360443678910) (lf 972858889278717972) (lf 1335431)) (node (lf 1368227) (lf 95668450885678) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 9298239969427482083368) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 137999850012710) (lf 8523620447) (lf 8523620447))) (node (node (lf 92368171745412) (lf 3309861) (lf 7305793448880598712356) (lf 92368171745412)) (node (lf 128105521160329) (lf 1144030862041055299) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527523827993837576) (lf 954862082686713908) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15369543845) (lf 1130537662458789992) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222791) (lf 3359067) (lf 130857453863016) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 1143993478645547024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 1135024762163740736) (lf 16309199059) (lf 16309199059)) (node (lf 139104396091597) (lf 7969876220142187741192) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870386419851410) (lf 1143993478645571600) (lf 8707908156658962727000) (lf 963870386419851410)) (node (lf 3825655849) (lf 9371954881531346681884) (lf 3825655849) (lf 3825655849)) (node (lf 9076798001593970114710) (lf 1044920334828765192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 8560181039900245147660) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 108861718052886) (lf 2483200005)) (node (lf 125906229502117) (lf 107214598111286) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 11543248940) (lf 1630403) (lf 1630403)) (node (lf 6510338137) (lf 15570526312) (lf 6510338137) (lf 6510338137))) (node (node (lf 42333143932939) (lf 3424565) (lf 118758396592166) (lf 42333143932939)) (node (lf 8633859947400709554314) (lf 1144037463741677664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59929625468997) (lf 9298167918430513791028) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257831) (lf 7969660047360073564168) (lf 15638257831) (lf 15638257831))) (node (node (lf 79724123619464) (lf 3260777) (lf 8560181064089500958776) (lf 79724123619464)) (node (lf 134702322573461) (lf 6346436651858344083484) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400518164) (lf 16912449608) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13503584177088541573222) (lf 1071931485487497224) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1261056277933637640) (lf 1008892084880957468) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 516147) (lf 8855256897381701435422) (lf 516147) (lf 516147)) (node (lf 15034163412) (lf 137998105182220) (lf 15034163412) (lf 15034163412)) (node (lf 1135041812513980596) (lf 8560027918612425900046) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1543577607) (lf 3244301) (lf 8560172038198548529174) (lf 1543577607)) (node (lf 100616656707719) (lf 138546787147840) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172895966150788) (lf 98967723868206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 1044936279022436408) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 3547567) (lf 107764488110136) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 17047249022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 112162400469046) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789404841) (lf 8707601867903835865096) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5704687637) (lf 3277175) (lf 8707755023276515573828) (lf 5704687637)) (node (lf 31339772796967) (lf 7527082315773431414812) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406036) (lf 138552693194836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114718439) (lf 666609716033650700) (lf 17114718439) (lf 17114718439))) (node (node (lf 12684861589) (lf 1080950779504255006) (lf 12684861589) (lf 12684861589)) (node (lf 2056371) (lf 131951999451166) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 1130512368053829652) (lf 1827019) (lf 1827019)) (node (lf 135805995245751) (lf 7231799298206673846292) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 8707610890496253411364) (lf 11208417415)) (node (lf 31338833174537) (lf 139651063988296) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 116559910174766) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 1130538759554515012) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961376916589078724614) (lf 3391821) (lf 135253084520516) (lf 9961376916589078724614)) (node (lf 1071961176664260774) (lf 6715389541134645952528) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 589888) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224444023324234301610) (lf 118756383326216) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080563219) (lf 702640711203520528) (lf 1044943972181082182) (lf 2080563219)) (node (lf 100617327796375) (lf 954848888547246108) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 139654889193596) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107241) (lf 9395896332) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671595665) (lf 1008898686447255592) (lf 10671595665) (lf 10671595665)) (node (lf 12685058221) (lf 100066832859176) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1098963531296833558) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 828743700665794580) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1597579) (lf 8523849841) (lf 8707908119275567382548) (lf 1597579)) (node (lf 29140078370853) (lf 13087653934) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 810742495222071340) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 1130537658029604902) (lf 8523603999) (lf 8523603999))) (node (node (lf 5033517067) (lf 3227943) (lf 9076680879959936892964) (lf 5033517067)) (node (lf 8560118005452542083208) (lf 1135024762163740739) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 954862082686779444) (lf 15772262603) (lf 15772262603)) (node (lf 7986815079) (lf 7305541231908302716936) (lf 7986815079) (lf 7986815079))) (node (node (lf 9346855575561) (lf 3318163) (lf 135255768875116) (lf 9346855575561)) (node (lf 64325255864371) (lf 112159850332176) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309182611) (lf 16107044928) (lf 16309182611) (lf 16309182611)) (node (lf 139104127590573) (lf 9002893888271801679880) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825393685) (lf 774704902311346204) (lf 3825393685) (lf 3825393685)) (node (lf 4362543145) (lf 92369580261406) (lf 4362543145) (lf 4362543145)) (node (lf 5973401685) (lf 1130538755527983112) (lf 5973401685) (lf 5973401685)) (node (lf 64328208916533) (lf 1062926485121794060) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 130851950936086) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 1144014371850010678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 7822338316140471222316) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305049) (lf 15973179502) (lf 15101305049) (lf 15101305049))) (node (node (lf 42334217805837) (lf 3211577) (lf 828753596270444582) (lf 42334217805837)) (node (lf 11068316684945203691532) (lf 16107724912) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827885064449117683724) (lf 138550545711156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781959) (lf 82472499068936) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 3162479) (lf 9076689898154307928120) (lf 10134659219)) (node (lf 101716973625493) (lf 8855193845887406506012) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 117661435084876) (lf 134704470319301) (lf 134704470319301)) (node (lf 140203907735787) (lf 8707836055084459556872) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 221203) (lf 13087506460) (lf 221203) (lf 221203)) (node (lf 94905178124558540946620442) (lf 10603724830) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007709) (lf 10403037198) (lf 1007709) (lf 1007709)) (node (lf 1135041811574325428) (lf 9076536752677232869390) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2617368583) (lf 3326223) (lf 8707754997987748134934) (lf 2617368583)) (node (lf 127005875364007) (lf 139651063988288) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 95662343979054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 1130537659237564472) (lf 1892547) (lf 1892547))) (node (node (lf 7526974222789667537028) (lf 3342661) (lf 127555697705016) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 6641530507245635469328) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 116560447045686) (lf 16040681671) (lf 16040681671)) (node (lf 1080992019110461608) (lf 7231871349203642138632) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 117110136283283) (lf 3219847) (lf 1044942872669454404) (lf 117110136283283)) (node (lf 30239992635415) (lf 7896026204447548293148) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 9371954913417183887446) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017710) (lf 6125057699778824273932) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8117414155484147122316) (lf 1134993975838007326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 8855211866882985787432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 1130537656821645332) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 7231862348601457147924) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1140924423) (lf 3490077) (lf 107763145932836) (lf 1140924423)) (node (lf 57728185999397) (lf 1080976073842098252) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852101) (lf 9371909855430677545006) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564549) (lf 1044943975603830854) (lf 7852564549) (lf 7852564549))) (node (node (lf 96216999387275) (lf 3178833) (lf 129755660517446) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 9371729694952907980816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 1080976068271767616) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722466349) (lf 134149546344456) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5838725143) (lf 79169334018064) (lf 8560262136579375169606) (lf 5838725143)) (node (lf 135801968320663) (lf 8265060165114212745244) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1130493675550572552) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175186156) (lf 7305739392490930634764) (lf 16175186156) (lf 16175186156))) (node (node (lf 10604478608) (lf 94568939257900) (lf 10604478608) (lf 10604478608)) (node (lf 16980091053) (lf 918826688061177896) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 11007123492) (lf 15101305045) (lf 15101305045)) (node (lf 139104664527069) (lf 9002839851673342902292) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 1106053) (lf 1139548161054572732) (lf 8707745989688981749780) (lf 1106053)) (node (lf 15033663632) (lf 954857684640227372) (lf 15033663632) (lf 15033663632)) (node (lf 4362592287) (lf 9298077839840896450600) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 11141341222) (lf 16980353237) (lf 16980353237))) (node (node (lf 40134926016521) (lf 3473695) (lf 129753378816036) (lf 40134926016521)) (node (lf 128104447402149) (lf 1144026466477916236) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 139649654702126) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 138003205521488) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671497359) (lf 3424597) (lf 15972810832) (lf 10671497359)) (node (lf 92487031301390908245950482) (lf 819734301850910736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716473473078755344) (lf 1008922871206674496) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507057873101) (lf 7969822176946659196936) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145171) (lf 1008885487811190800) (lf 1062968266563715152) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 8855392004271011168284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 882790748243132424) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852679219) (lf 7305793435686459179020) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 872488965) (lf 8523620417) (lf 8560027923010472411158) (lf 872488965)) (node (lf 99517413531813) (lf 954862087988478004) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575929) (lf 9297969755648862617644) (lf 4362575929) (lf 4362575929)) (node (lf 1827031) (lf 16845930564) (lf 1827031) (lf 1827031))) (node (node (lf 13624270987) (lf 3391789) (lf 8560262117887677497380) (lf 13624270987)) (node (lf 3020251147) (lf 1080987068958376032) (lf 3020251147) (lf 3020251147)) (node (lf 44535388921925) (lf 9298077846437966217268) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927719) (lf 8707502788712033533960) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225023080250851340) (lf 3490145) (lf 8560172056890246201400) (lf 1225023080250851340)) (node (lf 64325255864341) (lf 138548129792016) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 1080976068271767624) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007368015970476) (lf 8707754990291166740488) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3825377289) (lf 89620667236380) (lf 3825377289) (lf 3825377289)) (node (lf 12416630964) (lf 810734798640676894) (lf 12416630964) (lf 12416630964)) (node (lf 6510288981) (lf 1130494775330652172) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576181) (lf 6051207674188580175886) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 7969822184643240591382) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 131952334995520) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115943859833552900) (lf 9298113870836938735660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 16846340214) (lf 876647) (lf 876647))) (node (node (lf 112710479093899) (lf 3350935) (lf 1044926379995037734) (lf 112710479093899)) (node (lf 95119232770189) (lf 1144046259834699888) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 963870381587300406) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129453998121) (lf 7969669054559328321544) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161436819) (lf 3178869) (lf 1107986671322398776) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 94568469331996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771141) (lf 138552156323916) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192058031) (lf 8781713103371979554824) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286173) (lf 89620801388574) (lf 1286173) (lf 1286173)) (node (lf 2056381) (lf 112160789856286) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 1130493676355878932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798732086116386390102) (lf 118756785979406) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 9597689991) (lf 3424531) (lf 8707908120375079010326) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 117660831105096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 1144009971319963694) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 972885277557686299) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3342663) (lf 108864805060676) (lf 1171471)) (node (lf 11142328850567594819598) (lf 711647910793822224) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040648847) (lf 9371909859828724056118) (lf 16040648847) (lf 16040648847)) (node (lf 7449976939) (lf 8707610875103090622472) (lf 7449976939) (lf 7449976939))) (node (node (lf 810733704834072708) (lf 3539325) (lf 8560262135479863541828) (lf 810733704834072708)) (node (lf 101717107957927) (lf 954848888547180572) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 139652339056726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584211049) (lf 8560027917512914272268) (lf 7584211049) (lf 7584211049))) (node (node (lf 10551960982613777399822) (lf 783718705078321192) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389140541) (lf 810740296198815784) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 828744803063103510) (lf 1810525) (lf 1810525)) (node (lf 1144050110474928310) (lf 108861583835156) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1597573) (lf 8523800687) (lf 7969885233938512265236) (lf 1597573)) (node (lf 352291) (lf 11543273516) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 123156577386536) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 891803996086911014) (lf 16980353181) (lf 16980353181))) (node (node (lf 92918464454789) (lf 3195173) (lf 7231952429390097743908) (lf 92918464454789)) (node (lf 101716168319113) (lf 14228414548) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 100067638165556) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 138005084799056) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222795) (lf 3424599) (lf 129756868477016) (lf 11745222795)) (node (lf 12282388627) (lf 954842291477413904) (lf 12282388627) (lf 12282388627)) (node (lf 7718232147) (lf 1008923970718318656) (lf 7718232147) (lf 7718232147)) (node (lf 139104396091621) (lf 9076626821371245559816) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118209782145159) (lf 13087408144) (lf 1108013059601662032) (lf 118209782145159)) (node (lf 3825655861) (lf 9298122869240100470812) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 85221278613512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 8707745985290935238668) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1409392645) (lf 7584096321) (lf 7305658333195195957270) (lf 1409392645)) (node (lf 125906229469349) (lf 100066497396790) (lf 125906229469349) (lf 125906229469349)) (node (lf 614467) (lf 954857684640202796) (lf 614467) (lf 614467)) (node (lf 1826975) (lf 2056272) (lf 1826975) (lf 1826975))) (node (node (lf 24740152582155) (lf 3457327) (lf 107763280150566) (lf 24740152582155)) (node (lf 15772000427) (lf 1135030259721961539) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 117659824472116) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927463) (lf 7231790284410349322248) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956877) (lf 3178857) (lf 9076680890955053170744) (lf 9731956877)) (node (lf 101716973740197) (lf 7895918118056491204636) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 1144031961552699464) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826572574767) (lf 972852292208951304) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261038683465875464) (lf 918820090991370268) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 499763) (lf 819741997895434270) (lf 499763) (lf 499763)) (node (lf 123159866687700) (lf 882790748511567884) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664330421) (lf 6789140487533087719438) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 7231862348606289805445) (lf 3211529) (lf 7305793441184017317910) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 1335360) (lf 100617059377319) (lf 100617059377319)) (node (lf 954875284410613892) (lf 131952938975276) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892581) (lf 101163324801080) (lf 1892581) (lf 1892581))) (node (node (lf 112710479126669) (lf 3473729) (lf 8707908129171172032550) (lf 112710479126669)) (node (lf 1062952877763674276) (lf 16913031292) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 12214403126) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282128667113555558440) (lf 6789140484234552836104) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1946329093) (lf 3211639) (lf 891820483728162884) (lf 1946329093)) (node (lf 9002857884217955877012) (lf 95667980976156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 123159530176596) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114718443) (lf 81373255860236) (lf 17114718443) (lf 17114718443))) (node (node (lf 10478164998020038606860) (lf 107212987498526) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056383) (lf 117658348077086) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 828747553519894548) (lf 2056413) (lf 2056413)) (node (lf 13798732086115580952630) (lf 8707908115977032499214) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 10134610055) (lf 3473689) (lf 7305658340891777351716) (lf 10134610055)) (node (lf 31338833174565) (lf 1597512) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 112161863598126) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 1130531062973005892) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603750411) (lf 3457353) (lf 129755526299716) (lf 25840603750411)) (node (lf 131404458746023) (lf 6641584550441164013584) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783528078) (lf 138550679928886) (lf 130856783528078) (lf 130856783528078)) (node (lf 15906726059) (lf 107761266884616) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957683957892) (lf 3211649) (lf 9003056050843736145988) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 1134992876326354972) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 139653010145376) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129722695761) (lf 101164465455116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12819095695) (lf 107213658587176) (lf 12819095695) (lf 12819095695)) (node (lf 4094009373) (lf 819747495453573160) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 85222218137622) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 129752305074196) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1597575) (lf 1148555360443547838) (lf 1044916484390387732) (lf 1597575)) (node (lf 1400995) (lf 95662008434734) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 138549740404776) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 1130533259983028262) (lf 6510338079) (lf 6510338079))) (node (node (lf 92368641532038) (lf 3326245) (lf 7969876235535350530084) (lf 92368641532038)) (node (lf 828755251310133384) (lf 1080981565829988419) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135754527527676485877768) (lf 963869282075672628) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9003074085041038983332) (lf 76974940848136) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745353871) (lf 3391835) (lf 134155988795496) (lf 11745353871)) (node (lf 1482805) (lf 918813493921644560) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1144031961552699456) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091565) (lf 8560172030501967134728) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870385950048390) (lf 711654507528044572) (lf 8781713156148537688168) (lf 963870385950048390)) (node (lf 35737953542185) (lf 131951865233436) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 1130531058946473992) (lf 1777753) (lf 1777753)) (node (lf 68727329415221) (lf 8707754992490189996044) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 10066984982) (lf 4630683653)) (node (lf 125906229436549) (lf 12215148598) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 1144008871808335916) (lf 1663171) (lf 1663171)) (node (lf 6510288977) (lf 16846225512) (lf 6510288977) (lf 6510288977))) (node (node (lf 24740957921293) (lf 3522869) (lf 127554489745446) (lf 24740957921293)) (node (lf 1417261) (lf 16107044899) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 9371954894725486215220) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 8559955857719852957704) (lf 16577847527) (lf 16577847527))) (node (node (lf 1204243) (lf 3309929) (lf 8707755016679445807160) (lf 1204243)) (node (lf 103916265447589) (lf 6641584557038233780252) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530437) (lf 17046683720) (lf 119311307530437) (lf 119311307530437)) (node (lf 13503521126143666995246) (lf 1098953083654373384) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1261056277933621256) (lf 1080949679992627228) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 516139) (lf 100066161770526) (lf 516139) (lf 516139)) (node (lf 778333) (lf 1130531059214909452) (lf 778333) (lf 778333)) (node (lf 1135041812513849524) (lf 8707601871202370748430) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 2617319431) (lf 3162383) (lf 8707745990788493377558) (lf 2617319431)) (node (lf 127005875314855) (lf 138551552344128) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 8264961095818015064110) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1130531062167699512) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 3178821) (lf 108863999754296) (lf 112711552835717)) (node (lf 1062952877763625100) (lf 1144052852273938499) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097464460) (lf 9298077847537477845046) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132506789388457) (lf 9002749773083725561864) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46732801187861) (lf 3342711) (lf 9002902928456405270596) (lf 46732801187861)) (node (lf 31339772698647) (lf 7822230220953321111580) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 139652204838996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203773452463) (lf 82472767504396) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12684861581) (lf 10940039198) (lf 12684861581) (lf 12684861581)) (node (lf 1400987) (lf 138549069316126) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 85222083919892) (lf 2056415) (lf 2056415)) (node (lf 140204310323415) (lf 675621313334919188) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 9002758795676143108132) (lf 13355901063)) (node (lf 57728185999399) (lf 954875282128011340) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 9298113871936450363438) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852630117) (lf 108862053679174) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448974183116652550) (lf 3440973) (lf 13288210502) (lf 9961448974183116652550)) (node (lf 1071952929991475342) (lf 94567664025616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843418185) (lf 139646433034304) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 127552476479496) (lf 1941613) (lf 1941613))) (node (node (lf 3691175955) (lf 756694357259911184) (lf 1062958370958999622) (lf 3691175955)) (node (lf 135801968418983) (lf 10469572636) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881991) (lf 698134917183275016) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124990184) (lf 118756651761676) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 15100797085) (lf 11275624488) (lf 15100797085) (lf 15100797085)) (node (lf 12685058205) (lf 1008898681950699560) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1130537656955863062) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 7969822183543728963604) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335443) (lf 8523849825) (lf 6125057705276382412822) (lf 1335443)) (node (lf 29140078338053) (lf 1144009973803499566) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325167) (lf 7527082324569524437036) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 1130538757541249062) (lf 15101321431) (lf 15101321431))) (node (node (lf 9597722763) (lf 3260711) (lf 7969885242734605287460) (lf 9597722763)) (node (lf 1044936279962468488) (lf 1144031961552699459) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980235) (lf 12080185396) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 630578719991365640) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898509) (lf 3375457) (lf 135256305746036) (lf 44531361898509)) (node (lf 29140480991253) (lf 116557896908816) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 1135039055815114816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127393965) (lf 9076680864566774104072) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972877333) (lf 810737553593761820) (lf 5972877333) (lf 5972877333)) (node (lf 11511056563710617616424) (lf 94568603549726) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 53332287348809) (lf 698136016963354636) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724936101522781667380) (lf 8560262104693537964044) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 135249997512726) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 13086818368) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336097181701) (lf 7896125292435443646508) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709958095064) (lf 16846274670) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 8560118003799113007142) (lf 81000834017446539126980612)) (node (lf 11068532865973856059428) (lf 1135039055815114819) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939109294114947084) (lf 139650057355316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 6789077433839769534472) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 3244399) (lf 972878680488017976) (lf 12013707411)) (node (lf 134702591025317) (lf 92369446043676) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 9371909871923351961676) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194347) (lf 9002983960264349253640) (lf 16175194347) (lf 16175194347))) (node (node (lf 1286299) (lf 1134992876326379548) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 1144001175226941470) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 16845488142) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 91268994875406) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764852231) (lf 3408145) (lf 972859988790345750) (lf 4764852231)) (node (lf 127005338427527) (lf 112155286896675) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736550504384708614) (lf 963865983540789294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892515) (lf 1130538758749208632) (lf 1892515) (lf 1892515))) (node (node (lf 7527046280383705464964) (lf 3162439) (lf 129754720993336) (lf 7527046280383705464964)) (node (lf 11142112669538808283150) (lf 6715317483540607893520) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13624729743) (lf 8265105215404137693238) (lf 13624729743) (lf 13624729743)) (node (lf 128108541542568) (lf 7305658325498614562824) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516339626117) (lf 3375485) (lf 1062957271447371844) (lf 99516339626117)) (node (lf 65424633159703) (lf 8264961085922410414108) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 131955757547606) (lf 65426915254343) (lf 65426915254343)) (node (lf 1974385) (lf 90169349013516) (lf 1974385) (lf 1974385))) (node (node (lf 1302559) (lf 1144003926154002462) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 94569274638376) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1130538756333289492) (lf 1728667) (lf 1728667)) (node (lf 1144050111280365782) (lf 6789149498030877360148) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 2751537159) (lf 3522845) (lf 108862657576996) (lf 2751537159)) (node (lf 57727112224777) (lf 13691543628) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 123156980039726) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 1130531063107223622) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731956875) (lf 3244369) (lf 134153707094086) (lf 9731956875)) (node (lf 1466419) (lf 810727102059282448) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 13690830912) (lf 62127843418129) (lf 62127843418129)) (node (lf 59930162339885) (lf 135249057988616) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 5838921751) (lf 79169669586960) (lf 9002983994349209714758) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 112160655638556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1130494775062216712) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175186152) (lf 828739302619283468) (lf 16175186152) (lf 16175186152))) (node (node (lf 123155906789520) (lf 94568939323436) (lf 123155906789520) (lf 123155906789520)) (node (lf 16980091037) (lf 1080956277062434856) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 16845668388) (lf 15101305037) (lf 15101305037)) (node (lf 139104664527037) (lf 7305793440084505690132) (lf 139104664527037) (lf 139104664527037)))))))
set_option maxRecDepth 524288 in
private def p37870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c3e352845aa61b074c02180dca4a34944451530b8f1a0f72495c8c712ad236e4ae892b0c9909a610a8268907b20f446d53098d664c1e34386dea60b012c946530391c249ca980c01901c549de3559276a5ff1bac39252fd86e209a297dc42b005a111297ac43325e94be643b88828f9f0acc1ee47cb83b605ba324c7cf0c921f2a96ac02d25a94bde10686ab06be092a97ac04b08a54bce10686ad049548a635a9228a5e31aa492d52ef92c6248431c52ed91ca4b8c12452eb83a6010c40c52e9885a1aa42af845ca5974b2c45152e7800e005c348854708a54b968eb88e0a5c7247445052e191be235a96fc6610eb915e62bc85750bc94b7636792db88b64b66925892ea5af19843d952d5885619f42938444a4a3231c473845a8b2710d492845918b22174c2c952d38f121a4433552d18a521112967c6910a8e494a8d8c433236149fe02181d324fd4b361af92aaa597231c49c86caa5931aa42b2845ca58f07b49494851923a2142962c06901290e1e35e806d08cd0e161c283c9070d4b0e01d812d250d4b0634286dea47f082c91f52bf8f660c3439552ab841a4aaa95ec03f00da025295dc197032a002c0838092a57308341ac82770496497c36852b781e64ad644e885b92a6216a959c6670cb64ac62be8466a55f002c0038190a55b001c0c952ab8d4201841254351852a025a1a6c35107820d328eac07923a91f1e32687c7125625744a752a98c5a1d2440951e3883e478a613c3e707c20f8c61341998b9e172420d8816832b06640098194a54f0e7464c52a5893613aa3dec13d02cd1ede3cd8b888e571ef432987b68e4f1cac32887269157251445540a789e213a40538118a5471a7c36752a1854a0b9294fc69504814a761be837305314a6e29f85e4a533027c06d52978f121ed2135c419083a09aa94ac41706fd4a4e09e8192a523193c328875c91f7219425e88d511f54a3e463893891bf256c46f845a8443082c01882bb04414a3609e816ca5171bac3945289813e0462943c09f01bd1f9e3c487b88fc71f8c32d87e68ec34414883876122054a1610a86bf04d54a0e21985fd0bfe115245dc95911754a0621986530a3a1154304815b0aa949fe04f80dca4fb07140df80dca4f714543c95279842e0ab4011525b80b2496a93bc359049549d600a866aa4e71ab422dc42d08b5223e015888ea4e310b4032845ca4df224c4a4c941129149b618483dca4d7012c0b45269842a1aec335526791322132932c1450aea147a931c62109d5498629b9252911f082c23a827100ae0884045888f12ba213a92fc899125d497692588fca4b710b422d808b11be256c4265259891a11cc6c652579cba0c8c6ee490792b2241a92ac11909d5494e21992518082114a927c66b0fe61e3c2f2524d8416474c11244438856110a22cc42d08b1492e4ad88dea49317442f184d2a48f082c110524580d2024a920c7f32481490e215867308fe110a920c78b0bc948fe1918675006a088a91ec67309061b3a91dc7af100d206609e816881cb18c4210881881c3038400480e4a47313f409352378fe218a43ed8816a46b06ec206817b03c9130e3d587a50cd512f625e85bb098548ce2b5923190862212404c60b101105c625087f50c5a1d3c40c83cb0de905ae3f7880710121e24345866a813305ac0058170812f02640038096a45f01a404b48378096113a41ac005106e20d2436c95910d948b620f881aa4571a1c2265229842a0dbc1458268a44f19d4110522588362052911c54b0b5d48862bd8466a43f1f3432286cea43b081430181fca4370c441ee52198c0a135a90bc3090701484e0f4921302314856025816ca42700640c951fd837e47f2908d1a316fe02ec5a3520f827a065a40dc7f1103548362198213009a008a905c5130bc9482634684cb0899252e30285e4927b24bc4ad893c907b20f44a552078d2a01342285205923a236a901c95d111d48063c487e4a3ff04fc1ee4897827a01241a2816c9083210444b40ab838a02aa8fec5e5078e07728fdc5ff23d3126c2694881a3d222028fcc7f1103147de35f8268a3eb1d6c8f651f3842a09aa8f8c143032147be09e8190a3db126c27751eb822e0be28f4c96b123d479e0b0815b0045479615582f8a3c71fc4316875b1031478610a86c104d521564a98854a3bf1e243d948b78bfe134a424c849116d477630091db87f247663f78808a3af257446c51d58d8209a2485c96b1215243e43b8920914f258c45348439086243a8e9c8db123a22528e8c8b512b221e240ac7f11029473e46c895d12613176204841318b947363758722a3970aac17a51c98d621b62371c64f0fc11b86370864f0dc5471e35b87e0a38b085c10c83dca3870aac16951b3880646ca422c84510c6049a8e0c8cb10ef258c43b51bf844e0fd416651bd865a232c459c963116546ee21b84390bc946e6286856aa36f0c2415583f507b946d60dc85fb0399212e425890b0ad546ce1808364a3631a4422951af911a22664ad889891a7212446948af928a22ba456c96b115946b6289855492c3258c4b051ab919225a64b58880911324a4444487d92d625a2423c84710f946a60dc80b7039e469e09391a590ee258c42f51a3a346310405c8af6a34702dc05e8b1ca34306e42f783e50399467e0dd8617080e07928cec6f507ae17928cdc4a109d1) (ReplayFast.packedGroup 6 0x10dc2f084a30046195c8e28453068615427dbd23b24e524ce034908104da425c049811b213e4cc483f90850ee61a7c368892f1266492c462845b0a0a017c2528f4b096212cc7d88fb725931a3422852bba10606ac7ed509f871601a44b58298a12f01a484b8093213e4ae694981f90b65427e034909f12c64ad427686af2102425c83f84690b6618ec95291b30dae114483e52b58ba6176c275509fa102427c94dc4732109427e034838b053225ac83f5097871601a4840909f12c613b44ae90970d5e1a1c228849b012604cc26b92818eea1b6284fc29912d6427a8cec09b05ba03dc95a8248a13f467484f8473214d48ee47388a30491489e842827720d1484e35d8266a12f484c84f8469212d484e23e8471212925762e4895ca3671b642d885b3262e1a142fe8558a3531884952519d891211c4850496b8d82119a4b1c6b308cd25762e684ea92b746ec9c144538866114a4acc06f2575255635092b892a70fbc8d449458d6e4a6a4a0c6a525d924b60059280925301bc90949278fea467248ec43325a5246e03292c89233082c91349178fde48ea0e6c1b9039907860dd81e083cf06ec0f347fb8fd61fea112c20b0449088e1058222839f06e40e741d1837207420e4c1b90391072e0dc81ca888310ac22044478856111a48ac38d236507960dd81e483c706ec0f1424d841a093222ec42d08b909261068248848f083412348118fda204222fc42d08bd235624192d091172354445487f91aa21fa439c8d510e5219646a886491e324a449348c7925223c2438c92910e120fe463883e90bb231c42e4853918e214a41dc91d1075239648e88e491f3251447c48ef928a23ba431c94510c504ee4ac813a91db256447648b592b222d2458c963116120e64b1883891eb258c47a48c192d6230245cc96b117123fe4a08954918b254c47f430792ba0c1a419c95b10651936496864c8b8f246c2e348c39232171a460c9150b8d22c648b85c6877b23141de486791860ef241cc8c107790c1e45883068277219c09d400590720012419c833000920ee41d8004907f20fc00252b380ee4aca979c06525e50e1e21a838684d70854135529f84264a7a93dc7f324f5088633d8220a4cb10e493252a98fe24aa2939c06524e520263f78808a47f09f491f4837886620da904c433241148ae219922a8293070c0a447938fe61e4a15ac2170569204e3f88812902f1fc440b4267842a099a132c21504c907760df81dc8483084c120423f842608fa11dc213047508f6109823c84c70854131444f8866113a22ac43308a91bd63fa86f4900f1fbc40348058fde2012401c7ef1005119e21a8466862b086418a451f8872147a11cc213047107ce0e081f290171fbc405445188661142226c433089947de03a91f6a6d718b49b553658d7a4d92914c075245148de20d923681cb1fc407251e180f24782903c433240d4eb602f80651f554eae1e883cb07014e36289858a90af215c46b40fb81f6008a125c6a1041a4e3412542d7866a0f72168c2d107860b5a9d4c5cd09dd4e9e3a6877aa74b010404a53a3813603da9d0c74d0efd4b4601b92d0a73f10d42bd8386a73b1bac390539b83be081298cc68d263146de20b91b6a73304c4276539783f602629cac06b05124bf2451c8c711454cb613b932ca727126c26b539180824b129c7c6eb2335494634f9250a71b497c36751f7842a0df48fb52d9a5b21b329c5c5db0b294e2610a83710d7e09929c3c49b09d14bf610a92fc920b258c48252d1885619cc96851c1a38210a29c2c4a10e414e0e92085e5028a147a94dd2df0fbd15362a6929a92731a7449c5381841a0b741244445885611129bfc4dd0bc94df6106824aa65b0834350932ca61f0fe41ee52ed841a4c3c16e92eca6f70474045521f8d3e116a49cc93912ae487a9bcc6430d99475610a91d4a6ef043c01151d586de4752977d2ef12094dd634f92daa54719c495152fd8d7e4bf29b9c6ed0bc94dc616483dca6df203c6b9536d8ff235c2947c853251e1b329b5c75b24594c563a4877c8b0f161c98a52b180ee4ac29b4c53b0bc94d9e27285e4a6cb10d403b858908cd4d8e302855488a7012c22984510a9a4d8249dc95d12754d8624d85e489e30104146809489db13b42ea84f0a6bf19f429587a090af256c42b493f92a624fa9aec49b0af24c442f2535b85ba31629acc03d01294d5e34392f4929b228c3d088c712994d560f48192a6a704c404953518c5a46ea9a7c109012d4bd62a492f4917f25ac45f83bca69b1acc98b4c438ff2310a9a5c3f5069d4d2690e8205268f188431f53458f121f7a9a1c6830dd61dd439253418c82116a99fc03d01254cf610a91d492571f3449588a28ab700f404845578aae172c2ad52e980ca4ba299dc43308a54ce635886daa66f176c2ea858aa6070f4417948d991b225740329302a66b00ec0998090a6670f0c179533180764cbe0998092a65b0d5c125531988664c62995c57f06e60652994c37307554ba697492e324ef083493b53278682026239ac80f0e694c962ae87e2a647074c0fe52b18d6610d495853218c7a15142da531f8e321df298ec65d0cbe008a964c42d06be4b2497992e3a5c6239298dc4350d064c6602384cf08a1133626684c70bc94c5e34386d8a62b16042f253138c4e1792988c63b0b65488621a86b12441)) (q (ReplayFast.packedGroup 6 0x1ac07c828d0d6a099c37086df0d060e1e3a6877c81f300bc035896b070e03e4840902100b6250404a8041007641fc842907d0da63d7a4a0d08101f20e1c017902100b601ac4b5826d051241fc83d81a5128105760ae814892834214841869f2662116c7af88e12496475c49786dd20fa4b3c84589338ce21b3a36ec033126500be7d690691282017c840842d01f20e1c0178b07012e046c84e820d0d5a49cc47088e311ce2314451902102663d9c0bd817509da093435780ef1ebe20d4019907d0d0e4eb436e84a50ebe141233ec67d088925064a0802e960f09b414a8941204241a49a0907a9283427483f402f805e3eb2278c17f08b900be1c380f9210213c44a080970266408404b811b20fe41a4216805b041a4b849398f6711c2239c925817b02ea05f4451892f049a03bc8428f5f106a497c012802f20fa3f6c8fb908b0ce21dcc364494189e20e1c07c90812042016c136908520fe41a434f8941212e49cc48d908906a6492c846892f0d6e48048458ae78ce21dcc36644f181f2420403684f1012a0094020803b007a408402d908520d241f47af8fdb041a10ac04d8933027231a2278c06d08ce1a6495d838701f2420413684f115ce046c998919c95cf01b4049803b25a62c640bf817d160e2b9c42ec62f083207ca278d027203e40a402e82dd0ed2092444e8899127e24bc9bc8736870f420442e83871f5601ac4b58fb109e24ae21c3c0f910ba3e9c84c908100c20e1c84e8fb31f621ab434393ad094a3d8c04b811b120216cc3708fbd0c661d7c2b2845f24ba141a7b1c0f910ba3e9c8409099070e42747d893571f460a540ce8fae870f4ae47da923b00da0e1c95d86a100824b3c7de8fb9012a3eec1af876904da19c496592aa90bb426407c9081213e01ac4b5929b051a1ad404b80952582099c08d804100760b64811805b0b661b8436f86330c7a1d7c34184db10063d942348f632136026c259885c9ecb3d9484a90a521461fe46a3509fa13203e4840909f25364d7483f846926220eb41d5907d06124b3c343935712020d3c07bc3bf0711001600280f690bb217407b5095894a12c484a93ad80824e0e3438450a6bb4a6c14a9311a0f6420484f929b213241fc23480f9204241f49ab819d1fb54a6e84f929b21014b8635086ad2141427e840909900da258c95d84670c9e427c020845109364c442775099a102426497049018d621b7a42ec50710ba240284cc06d12c642629a0c357212d4c5e277849b25db028c06e52e1a10611c483f52d18d624d12913c30f02914096913907aa04740942349022800b216c002525f80661a7c49992e508b91b4e01989330d3e4b82368c6d30c821b42907c68d272547de2a791b0a36734b40c08ccea13b01b44b14f6b8fca1f7c20c8f5d8c6207ca7a5c6230c7d2c5e1e8838890af4df4229c83b114103e6840806908a6002c01280410076215c7a5819303be2c5c04b811b23663eb402f8f671eba47dc35a826705b203e442c885b23ae238c22d86410d5242747b5906d8962110a7aec05f1eba41b4907809b01ea216442d91d711c64d0422151b380d2215c4b1907e962f215c1468453011e09b4034800b032e0d4c0c98f4b12c600ec020908120fe425c7d592d3241e2c5c31792a49e9701a442b896308a601047a590809f633ecc2348fb09e9741fc234907c90af215c7d64c699066235a42bcf4b012e046c03484530016064c0ef8c692102010401d909f004a13b442b86bb04ce0b6483f805f210a03e434f885b11c6116a42bd07f00be3d9c7ae906d20e6026c499885701e93d9e02f925f24e531a684084530016010401d909f00d225ac95d8193032e106431784ef05f6126c7d69069211241f47af82dd096231a27a5cfad1e9642040348453008200ec136800b0326077c0cb83532366023c7b392d125a7047c7af52d184da01a41a991b300be421434f845b24bf238c42d80f501363d7a907cf5d096241b27b3cf65023e2c6a7a5d08100d2114c020803b04da002c0c981df032e0d4c8d9808f004a119c4b592bb0d323d9c7da8f4b1f723ec43b489331ed3473c9634f6780d209b41a991b3241e047c7b38f5d1ed23d8c02e937d0ed2497c963520f80d209b41a98b1b236748ec907811f013646cc284c509214211fc84a51b388ce25ac34c91b300ba4df444e885b01e9483e7b3847f1ec515069638673006e24c48eb844488a701a404a854108a60a5483d454188a601a4049809502661504968920f051241ea907c26d20fe41a496990971fb60d4c90752d3a75a10b47d690691ebe08349399097013600bc4738353107e04dc0cb52d184da046c233896b25761a648cecfad20d242247af805d2339150684085412535498625184ee8a83420403484672132193c6ff8dfd213e498499d854126ba1142963c6730d994aee35c8466a5733ed42398fb2a5374a6c83f523b9f6a11fc7d851b3a0e611fc836509fa10a11fc83e5099a10612248425097a4e641e697192f2926712c4921450988e611a484c445380d20254034909712660a3404984532572046c4b184ed0d5e4ad44ae826d210241fc2d993ad0c6618ec0fc84eb254a06540c9843709420d4c00f85b123661d7c36b850908a219ac47e85591132492c3c492f308b61aa483c445392c64ad44ae92bb027a4a4c96381c103d607d427588190f7a) (q (ReplayFast.packedGroup 6 0x2d046c0804f29d230e41a0880b18863902a74cd811bfa12dc33c8e2104f6088444a92050886539e2408e2c987312dc33c81bf0132148422388dd108208840448c38968337f40df8b41004a00f46e58151037e089444a9205088e054c5a054e58d0a1b62a71c48d09ce39f2a70c14d1065537e0df8151168130f62958c3ca9bb0dbc95754db823607f2a6cc6b504cd535e1e283d705a6178c2e88e391b52536426b8dfd0576535c2598e2ca9b336a471c83c507ae0b4c2f181c30ba20714109920d29b2008c26c8e25086a12dc7148a6108da11bc71a82931b0153660e181c529b1499e933808aa9b308f410986550045535e0e181c5140628140114dafa9ae12cc2578daea9af36cc25b8e62a9ab11bc92d41e382fa078a48bc60707f2245aa69c0bd039d534638387110cd5533e346868b0aa1533645d88cca9971fd4a64c6f10bc9062e2f7942a830b06140c58022a98f16442ca85130b69531612b829aa9870d1425354c185620be2a5fc433086e1342a5ec70f0e0a19aaa5dc7a70f5a19aaa5cc083025552de30986151a2d52d632d864f0f7152ce34891f7267652c606a81dc858b176c2ea858e85830b141d882c0a717189c9c584f2a95f0fbc05b81cea95b4574798846f22e952ae23484811e0552a612782f6a94f040c23184eca94b15dc27554a387fe201aa50c50d0b3a14c2a37c60f28dd4afe95f8346a93f0f8ca3850759daa42a413c9074a93b01cc2ca44a78d26090217dc5c5094e14ba17bc2fb07960bdaa4dc1090e9a0be2a4cc07308cd525e38a84d0a92b1d2ca465493849e4eac17a549188361f92a47c623291b107c8fc42658d7e0992a45c51b0291522623192a4a90f01c41315485a67a13b2a41d36512d60e02a40c4a3015551fe347823ca80b1a2ca028724a5bf196c96f547d86de01d48f7540b8f22502aa3dc68f047551e612782f4a8ef15ec2335475847651ce349868f101551c615282c2a8df0ffc8ec5469914e22cca34546d876a0cb2a35c74d021213baa34c2c307760cb297fc68b25fd519e25180ff0155519612187bf0709518e3e987d928c31c4c384866aa8bf089c1858346a88f18041fe86230836476440b91f90e1a511aa25c3fd2895515e0649456a8bb0aac084875b083e0be2a2dc227068d516635a86d8a8af03040115455844e0a5aa29c309069551462ea84d6a89f1a3499d544d8c02201aa25c6012865512635d8264a88f1adc0b5544586e2163aa21c30f0a2e0522a20c271216d50fe12d810105e550f643f8908a8770b34347823ea873089c1a454378a261632a1ac4610cd50d8e1228362a8671c5c8ec54318e320344169542fa4821ee2a16c7c51abd50ae0a881cca8530f4416754279a6616a46a954258a721792a11c301117d5076a0e84baa843041417c541f8d6a0992a0ec8f910f5506e349823aa83321dc4355417859a0abc3904239809208e2a0ac24f05e548e605d80ed03ce48e4817c863110d3aee817941500ca018c75d5415a05e3b7c0308ec2a05f015402b8059205d504e3449411807e08f2a07c6ad049150363dc87b306124c3aa05c13f062950269f883dca62301c498848d989fe2362a03c623102d19f6295867ca5bb01c496e523d8d4248f2a02c6610f71500e022823c91b3236422153e58d2a4f92a00c287047d4ffe3c68314a7fb18b440b47cb80861f2a9fdc267236e09a29fcc07506de09a29fbc0490d260d1411f53f5808e113a9f9c695009a11529f8c6f305694fbe31693ed8836205a9f5c6610ca21ee29bdc02700a64dea9f4c28323a94f9e2be896aa7cb013499d528f804e1a6c0918769251e022a2bbc5770ae217929dcc04303a64bac3de8521062e4ee422253e385ba136a9f0c549106d250634d8940a7bf1a042219247094a0adc94348df91be22328fbc04b23ed4d9e26f93668e770cf411f4739864a4f7a323c7390c8e1cea9eac6a7004e04749ea53df8cfe088a836c68120d94f7635280270246496a9edc49d0de94f661848382a7af1a9c02b812127ab0b74045926704914f4e35986dea7a31b0413353cf8c66081a9e6c6df0d5e1df2972c4a508b64b9422153cb807e0a4c96253c9920e230a9e3c693047d4f1601f8094a78701ac04a53c18d5e1b7a9dfc68904794ef62899312a77718149c953b580721a049da8323277323744208222a76f0a5404a53b58a5211129d9c03b01254ec634a823ea75f1a5411e5379807e08e29b4c62723d94d7601f8090a683019c049532d825a024226dc6a104f2092226ac4d50b9a136a988c2f125c31aec8f940fb827a03ec94952dd85e2484a7b4cf690db94b6628e8791029115162a29368a5a70c5c04c52cb8ce6425436e52b983be0802955c2c925371bbc05048679156219a92ec309068d48ee35f8266a4030c4493d51cf856619aa8cec5d30bb613ba135c26b213142962ec85e309d5428e2a78454a13f1a7c33992dca137196439050998c5e07ca84bc6f30143028415a5095a39e1b22814c1df204f18cc10050238aa205b280fc6af0d061dd436d4fbd895e490a7ddc5ff0c7d3ee63028fb5893613427d9c41b07b93ec603480909f5718044014fa792ba4d1a7d1c06126593d9e1a085509ecb487431f82049ec717f42a94c6983a6026258cc77321012c1e0e980aa9283116c3b492d88da717fc26840f98c0a47a2017cfad005e) (ReplayFast.packedGroup 6 0x1fc71a80031b0209fc4a38dfd0092372a001c05504da214c4b8807f1c6a000c2f183d7078a17641e685d1008200fc1668dfd04e6381c360809704ce4d3ca4d94e109dd251e13f828104f237f47108e0727d219e202ac07f1c6a25c402a89471b02123471649478082389423f8e2c8fcf070c0e0857d0325015603f8e3512e227ec0128da90bc606fc2e88055008200fc01e8e251bfa372c71684d30dba12c446e8841044605445b9405580fe38d44b889fb10a600947188da91b0201545d489470fce38825d4cc39011527ee33986751c4a01346fe47e7909e480c8eb80251ed239144fd87e71c4a2ea40248dcb0cfa39043c4833f0f712ea601281bf1bfa2ea402747e7804a01340258dfd1b96088c18b83290fce39024fdd20323ae009429084451c4a01346fe89fb04453da6428893716af1a743674a5f84660b324a3c84f2406475c4a38e250dba38b24a3c04d009637f491f8dca80ab016402b80551c52381c9f38de290a725c4012807f1c6a36a400183d7078a0704336864f0d1a1a3c3458e25059a37f4720894716ae3604027848714be148422288dd10a6210439c8e211872022c02b805528f930e60918e2c94bf38d46c084871bfa06fc52f889517534b4c1114a5fa40a297a5abce411bfa38941e281bf0ba20f4c2ef803d1b9615641a7852b06522fa45ab8c21011e02dc58149479bfa082c712842b1c8200941e281bf0ba20f4c2ef81c104da09f413f82731c423604703803d272a4fe46e58559069e39146f1852b06521e1409c8b5718422ea49af80b302f220cc4a3497192e238c2601c26d050209fc710873b1bf925e60e181bf02d125c603f8e3500060f5c0e183c5038a08240118213042a195c33282cd1bfa381c350827312f225c24fdc5490a8e372c1948e4092f3084c6fe8657078a0f4c99d85490a8e372c1a78e41065228aa4b8ce2d1b52178c2e88e2509a611fc7b4875f0e490826716807f1c6a36a42f185d108663894269847f0962298203fc5e3038617440e2807f0412008c2198e2d09a636a42198e2509622a0a42ac1ad1b0108266018e31078a0f5c10982cd0cca01fc00186831b52178c2ec83cd0ba238b41048e2509a612c439287751c7a47e4543880f1c8a48842744209842637f40188855078a06fc1e993571b964cec2a38e41069e19fc194899f13f602dc05986df12f225c40df899f042a381c1098dfd041209b461c82231b0222540988dbd029a017441d4c039c5a165c2ec85d10c7e18dc5544a5fa0da38b242ac1c3038a4c7203fc00300fe14a613686830dbe178c2ec86af0d6613a211dc6590e5101fe03f80030d06178c1eb83c50ba208ec3ba86eb0a52360401f82cd14bd14a611d80030d061bac3ba885500fe01ec7188e251b5217442ef8e2d249212c4a6a87251b96013c2a982290a52300a11dc8551c6201fc7128da904763604716889129ab048c2428025038201246fe906d11ba214c04581ad0346015c710947d9bc651f470348918352372a11dc07f1c4a2154718803d1b9614a42ef85d10aa600fc6d48e2d249212c411d8c0290ab01fc71280251b520f5c1e688550d321abc35a86b305ea38a44488d81007e00f47169249096211a411d8bfc91232244a6a485580fe389401280031b520f5c1e28855007a01246c082cd1bfa53a471e8e2d024612049ee906d1c52237495888531bc6015404554e98d06178c2e8877529c31bac52fc4d30e4921560018c431b9601fc7128da91c7a215401f8d811c5a12049ee8a5f1c51215603f804f1c4a000c3418da91c5a492425886df047737f46e583d7078a0f341e981c50382023c146829505ea38841a38119064636f408f8b0080ff009400186831b520f142ec83cd07a60134020804b1bfa36046e5807f0476215471681231872381c62186d923f21b7c1458e21068e0c8ca7085470e561c5491554e1878a17444038c9929bf32f4a6bc821197d310e34192809873297c71486ad08ea496a42acdcb1b02070434c86b50d66381c71480570336378c42a855d255e0d4c9798b419142239422f4891838a070408d811d023236f242ac1c30382064a03fc26d04e202fc7034003a9ae01fc712804d008237f46c0800304da09fc1388e351c0e088634380bf8d6a1b7a001d4d71c7236a403f8e25047601346fe82bb0082360401282211122225442a8851168238d471684b30246123405f800301152d06026804b1b5238e46fe82bb1b960f141eb82d30bc617441e984d71c5a48ac25985471c820d3c1948c1e94bf4ac433cc19b1bc508ee0258dcb008208ec6c0407f9b5238e4a6b83c507ae0b4c2f185d1087619e425b84d916820aec6fe803f009236046e5807f047706a4718407f8092372c01f8d81087600940df85d10bbe01fca73844311ae226452f823b0d2639042ac852b194205445bc4a5f8092372c01f8d8103860704136819b034e378c71092af03260a0c1a9857d1c0e4bcc714407f807e3604116823700fe121c2378e3527a638a203fc22d0092372c01f8d81085600940df844311ae297c5fe8b7300fe02cca704b418ba2178c21d84d91b5238e425b94d7078a0f5c1698b41007e01246c08dcb187230f60d38e20987330e46e5833f29be307a61ccdcb087617442ef8e410ab230f25a0c5d10bc610ec26c8da91c7212dc33c94d7004a0f141eb82d31bfa)))) (q (q (ReplayFast.packedGroup 6 0x2106359800700060f5c1e6884109ce0bca46fc0070006010c6e580451bfa38e4059852900b2069c71086e51c0e24e4357884105b2237a372c28b25fa1b924a3c5d9079a47e246fc6ad1f6d213e0978946908300340078683078a174437587750eba39f439080d70e451b760aa815315b90dce14593d2816701ec71c86dd01664c641b980b30dba38e498c8e6d09023a22059c0b31c691a6e1098045004502ce71686dd016621044bb804711be011402185291bfa38944fd8dcb0d3636f4029808b109e475c9018c0308891a6e09785291c7206fc34d48df8a5238e40df811b024238946de869b89ce38f434d8769258e24c48eb920315ce237c0704977908202cc21a86dd0a5238e49ca8e0f1c3225dc6fd8dbb011537ee0e181c500a2015c01182131bf525de36e88411c1e38640598435272a01ec294821b0536384c045805312ed386671c81bf038a046c06d88df23a62b9a4bbc9770115384e71c8dbb909e475c5734977838607140288057004636ec09789769c1f02cc21a939510821b7429481bf038a038c93e82b70236383c48c889510a2022c02b8053025e36ea707ce39038a06fc07182cb1bf9210636e802b1c7102ce36e8e3901661bac4204da5a5b624ca601c155044521062948e39037e071471480590d3e2104015808b109e21448eb9203126e237c57380e313f61b343af94d495cf12942678e2d2486389246fc5291c720adc16589191bf900ae0df81c50055210602c8e39037e071408d8841004a00b406e84cf1c49210608d85291c7206fc0e288df01ba036c25284cf1c5a0adc1658e25248637f446e88411231237e08d869f0a5206fc0228dfd11be011c71289fb0d3e4b9246fc0e1056e237c48c402b804a00b40158e251bfa133c16580e28dbb14a400186dd15ce01c473b8c03247e36947078e1927ba384a91fc6dd180638d496686a1139614a492d8e289cef38d429486dd15ce39dc4e5923f0d3e496c966c0271b5148fe36e8e289cef48fc744847b1ced39f60b58e418bb20f3440b4def8ce6110a601cc0308f611d47444c039cfa123473b4ae78dba4292124c6a704920b746de46dd800601cc03c8077002a14a471c8e071b7a38d46d48de31c5a1a84013848d27ae4dec71e884f109a214437586b923ae226449b86dd259a3894722891d15ce3902294ce3904da14a49fc8def29c61f1c001807904da14a49fc94e30f8e000c6f780711805538e71a827f1bf9300e9fc85e30bb2300c27953f9a8fa3602601c52904da37bc35d94e327f214a41368de31c6a09fc6fe868f0f8e000c0038c030336372aa71ce3505023882914c6830dbd1f1e02294e28dcb0f342ec901f23f238f49148de304161ad410a868307a6177c72294ed29d61a8c4078e290b2a39043c9842d0aca1e1433f87c715421b9433554ed8d064f4aa75c6b5258153a67038dfd04e236029afc56319c520f641e935ea9c71a3c165823ca9c304b4001547da8fa5376003803b000553561e285d10e4e1c943458806a987070c0e286630cca008aa3ecc3904da02449f4c133000530e62f185d900ce30e2580c03d02d12bce57980bd16014f461eb83c5037e071406e80e1008a0b3a9cac1c3038a085403c8022a69f0b3c98ec5e3037e17440e280e101b6011c26852d381ce13aa940c61d03cd48fe23a94e2a41b19bc13c86cca3472c8c59488271625370603c93d09b67232c2144d9f9156233a6bcd1a315c535de6bc8d77023a047c6c74d779aee04846d94d799af2367c0918dc0a0db178c2ec800320da3da461c8134a0db000c0818f69837e3d9e0e081fc9bdf381c13c8e34987301b42754ba9820604d25b9c47527b927fe34186af250112ae25588c093db1ab422f49cb800636a44e58dbd023e38b24e5c067187236024d3c43509d125ce0e181c50866010401149718e9a0bd24a3c3d7079a07140e0811909ce0bd249cc45701652356084813490ab066c6f74853879a0f4c91092b1070519e634187250cb21b6222ec04929850dce1b98487091a398a1b9cd8f08fe361a125d20312621b2a104c6610e5102ce2f185d909d101fe02c845c80ab1bac934400380060154710885500fe38d400180551c4225c40598213042a37f414c827d13d902ce03f8e350006015471089710166070c0e28209004502ce020803f007a38946fe8dcb04fa4ed202ac00300fe38d40e181c10166064c0c8835306de0dcc7038e450cf2251c46a89fb04962d5c02b89311b02475c02a46798bbe165c2ec858b086a3914350855d038607140e089710046084c6fe867504e6092c49c805700ba228c6c08dbd048e0b6409881188167000c0e181c51bc619e442984330166008c10a8e0690a7165c4298857838606fc2e885df02d23d9c0b340b39bc601fc71a86a1000619e44b88da907ae070c1e281c50866483401182cd1bfa00c41398061041a06fc0e08973134e27fc4e580b302ea05ec42b4971891238b233cc6790005251e24784831b02010471248d584e609e46fe803f1b0119e66f18679007a214e0cf8dca8cf3378c0d18d8080ab010401e8e2511aa372a001c07f1c6a36a40e0897100aa000c714869f0cf23604020803f1c4a37f4236827d04e638847038e2d272a1b74a6e8e4511ae378c92580630aca117233cc27f050209e46fe8e211c0e01246e581c129ba19e2001c05512e2) (q (ReplayFast.packedGroup 6 0x556e3a4881aaab30e7460751eb8e9a47aaaabc3f92a6d2d161f283e3168955568e081c8aaa720946b555518e2e378a1d8c3b10851553e313896aaa9b1c1c9ed554b8f7e55263968810aa8f089c16855458e320b42a7dd4fb0b19550e7ae8d9f9b3e527aaa0c71728dd54fe1ae85c303cd54f68dd816aa34f02e48d3553b8f7e4aa2a9cc62d23d954de38a8808aa6b0f9461e55338c5a1d2461c553189da4cf417e552f8c5e1d3408b91ecaa5b0864a7f552b896e448aa94c5c928a1549e3fa82af07b90d760dd8969115a0d7445f54ed8c3a53b2a7ec0d929f9549620d95238c5a47e2422c845110d541e089950685bf22e4456824507220b7a736d1ed0936044c73653778822079a088c11526ed042e088810a853b089c14e5521a82635baa8fc15f2961547614c806b0541503e0768411281d546ea4f9519915621ea1b1cc0f072233a216fc36307760b7aa8bc41b2a2b18b43a491f8aa2701d413355118b3a353aa87c7b3069554360ac815f0045542e3d9834caa130e4c67445418a561502a83c10d0045541612283912159042e08580229767337c0be8bb2aa070c343c9483d907a19f2553c049047921c643888d095472a8c553866aaa03128437a54ff8616008a1aec2df06ba0782a7ec60d03b950563ec9414a9f7176c27454f9893a127c15a531d8ba2178c98e84d6a39f47148e783dca9ef101c2018bb2a9eb01149df54f1880a53c2a31c7490c5a106ca31881aa9e70eac113829aa9e3100c62b54ef861a0f72a76c0ed03cd53ae329864f0fc94f569ea834e934f10dc4d354e7846a0b42a71d1bb24f146ae8d58428a9c3011c22a54d58032065aa69c78f0cd552e63168812a96701ac13154a3814a0ad2197c32f07b951de4158d6aa87318c4210881aa857058c0ee54298eae19aaa0ac7d30cd5504e6fd8204a81f186c0f3540187f6036416953f981da36ea9f6c75127b54fa64648428a7cf10641ee53e3844e378c1a341818302186c0f253df87ea089c6f1834ea7bb176c26853d78bf652ba3bcd37b0ef14f561e882d4a773020c0da53b585ca22b446453af8e7e1d1433553a385560b3a9cac0bb29714dee3a087470cd548e6208923891b3140446c528f891a4a3a906c6211c3127ee24789fa908311cc42045bb8d42483217dc5bb05f525062398940a4bf11cc92f509f88da427a73ec6911cf938f624d8e3c96af19c45ab485b8cfe216a0f1c61b03c54d561f5942aa47b09dc91e531b87ea50e2980c06f26a90c1e02b93e2827706f409d421184220c1a978c3ef241d4b9631091eca5b718847dd4cf387e633ca96ac5ff27254b36032940e8cfb00dc33e529f80d24a4a94ac68928014a1603b93e69cef18bc73b4a338d1e28ca4ffc33513fd272e34889caa4ff10d49ca5275809a4eba923c60f2945490e149941292d701e44b5523f809a4a7a919c41f0eae094c8e5520f8bf2534a8e9c5f92382534a8cfd20726320b32851c16103b942562f9815307e607327dfc24f25293ede31193ec9ebb0f8c2144e7d889a1834a594c3d8bf230f273bc41d022e07ca736c4e90bca391635e858108cd38f690784d29c6b05ec8cf474b8e960392718c18d10b938a691981e49c430f2c1df82ce9c3313bc2e6863e9c27186c0be81e49c1f105ca0a4e078c62108440b4dfb8e9203926f1c3d10782089c1674dbd87ea50a41a44cf38bf6073a5b1cb63017233ca6ddc17b03c136a60389284987330e4277454d80961534a274d818e3e2022621c633040930f605c81ce98734a2403984e89807107c3a5881495cf10847ae43558776100c214835505bd28ce02282cb0481132e26284cb0bc91f2e097927e83b7010c0ed93010f9527fe09f93fe89b7015c26d49fb8ce6425496a49cb8096428a4bbd09d0c4e1a1c2c993ad0c0a144c9b049398c0a126c9de491b9f5a3efc1388ea291bf05f40bf8bb68d37070c0e2869a912315ec3f1485b8652088a42bc6bd28ed210603289408fcf01dc3f3402b80563604420885700ce538242bc84127d201b4852484f82fa378a420d4dd1872024a372d2c70a8224c49018c028d4b019c275445b85260b32124c0390d02491a059c01724e900ae05985291c72092471488411c5a00ac22d8e3d0d4a000c42d884e8d4b38e401586e5049238a442085e30bb24c6471286a5025e13aa352c5291c7206fc0e280dd01b6129415b82cb1bfa1a0442b445b9c7200ac71686e5049238a442080590a5206fc0e286a527ba496c22d8da902360484470931901b636f48eb92031c4a0b2c9ef8dfc90b71ac4621402b804e00ac6d448578886474c923484f9c8a213c0908dbd00e201bc703891b1bc5213e9788e44908311d47164249909e21040398dbd086a1b949ca8e0700ae02cc2948e3913fe38f412482dd113a216c42b89cb274636a242bd31b29ce3892427c84100e636f421a86e5272a381c02b80b30a5238e44ff8e3d27aa36a401593d71c59210621a86e5272a02cc2948e3903860714001802300564c6c71294e7108238c442781a31bc5213e7188e25042637f43408003109e38849da93b91b95213e71888571121210670383cd07a648849588e450712378c1af8a328dcb001c00180471c4a539c00380030086372c0228dfd016638e442086e51879210646f8e29000e000c01280b30a5238e47038e2d108238f49eb884f1b79) (ReplayFast.packedGroup 6 0x45c31791bb0ea6256c39288a98dda13ba130d2470f5a1e9c1fc946f023654dc55681bf07f21fbc20e91c50c1e52f49bd82530daa530417b81dd25864a1c116829a82bf0f8c161410b9a32587cab0946f248e1e9c0df83f90fde4a6c08d8205083a57443d6891702165034307815f0682077405682a32ab21bdc73b8173189655b41f182c3115221b49dc8c0e82bf4a6cb0f87ef2ac2491c0df87ad122e046c102841d0f4e042ca0682b107f20c243e795d1238a183cab781dd02be056455682608217587cab081bf07f21fbc94d811b040a10748e2961d2bd2587cab083ab2ba24a6c08d820507f2491c0df87ef083a471430781171cee18bc3a691bb2a62077419a815f02b2042c03b84ecaa631d34a98956eac7b1bb4279553187a20f24a98563b9de61dcc77b5639800e05a2b1bc04b068d58d601e8296aadf074cab756338022001c06f495b9cee18bc24d84f30bca160c4ad5631803a003c06d562f8c3a10540f2562d87f21ebc303880aa5031054940556daada34c2438c87103695426a848d1886c70d8c664839517ed58ae3a691ecac53366c3fc8d98a3eb18c408b91f4ac4f100c21456258d121a141a65623822e588a5e6c17f02f62f32b11c74d05ed58863a69485a90a0bdaac7c6610cb21f92085c02302160ac4ac74237846e0d32a46d48d102a18a435f87e4ac3f581c8f1929aa983587c0af81590216530417b825f0045587e10b821505e9578625093bcabbf437c83d82bb1edd56fe34884d8847b0d1cb05823cab37094c17b47cf8fea1f3a3a9c7530eb219aaa90c1890306008aa77c7f329dd4fc617c82f30d7609a2937d26f1a31482e302920a814b02949f8529b823654843f783f92ac206fc102929b0842550e8e2961ca8ef2b9c2c484eca537046c10295212ac206fcae883f90fde51dcaa1830908324a6c1ee4f4dab363d3408e81211ee94a6e30783f928de491c94d95beaa8731fcaef95e12a42558430783f928ee0e2ca3792470dee0d040ee80ad2a863462b0ec60f037e51bcae286eb01c9586e30588090e165712a8fc60d07ee547a736d4390c621fc4736561989361d2427756178ab656840ee56158a26584e98c8558ac23146c2f2560f829606dab06c8852bcb21b40d9543589de13b42509434aadf582ca018346a8ef55841fb81bf2bca1fc4a3b860f28de55e421080e5238a1bacae254779ada3464ab79476ac170d1c349834a91f723ec095556faade5792b04c62d0e92126c61c55e59ade3464aa995792c0e31fcab081bf0c1e5744a3786f71a3210241fb9537122e491caf28c4b1eba232c453949f01763502af2c7050f4e1a2c3f79559155a542420c940d238a0ad4a5e80a50152095caf295a703db07b44ad56079ade34644108d6cac0b1284394560380ee065aae9c49b09de1cfcae953e786124f9aad6c61b0b3a56b2b00c88510da06baaffc96d102157f62d4843d0a5a171425c55fb85320a8403591f2abf3182c38a880aabef546416155f58d1e4732af9c06f032157c60338090abdf4e4c26895ed808e4a62af5c62b03e557a6aeb8d18abcf181426855e58c5606340f955e38d7a1f82af0c40b082633aaaefd5d11895577635f87e0abb7546415e55d984fa42da4b3c87f12cd3b9634586850eed3b2e76d8ecb04fa3b92ae9c4ef0e8a19aca68869109a1553639e954caa3b0314a8e8022aba35484ab0860f037e1fbc1fa811b2ba61c34ae8820508424714ae255d19a325744aebd5531add575631891baaba75484a379560ab331abcacc55d1aa425504ab055cf8dee51ba714c61b1c5156d63a795b4ab9346940955419a83206daadec5f52b915606ad0803b2b015106ade908528823bdaaded5bd04f209fc83454e383da06240c194e2ab9b21b40db55cb8bea0f94ae4c1530399571ea4087590046097c17e4261a976008c13081892b4d57163f78e0701ca18c435b953caab3556468c55c388320812ae0c11d1dd90d161fa8345059607729b8c7ef07ea183c923946f06820cc49b881dcab7f0d040ee55bd9d9a09cc76c55bb8e2e1df2adcc3f5046655d2ac2c3f504665612adbc62d23f2205c3a79414ab6b1d54a5d55b387ea1eb438e8804ab131ac4ac487e0ab6302e40e555af818a02aaad2d5a5110946d61f991b4aa035184a80866aab5b143471455ab8c525232ad4c46d1e4116462738590ab4f0c241bf55a590da06d2a90d5211a31568e21e915a92cf259c3fd55a180760242acfd50721313d367518f4d02463f12ac9c3f52b2556766c18e23050238daacdcea31d2e047c77955998d62206aacbc62709d156561e882cca9f7189ca7d5593846a1a141a4559190c621baac7c3dd0bc202aaac6c6b10fc1562e0048118956b207455a55898ca61b6aac3c8b910e9561601d82cc9b7b08d46de502da05a3ec60348fb12b07002c0cb558180220372970c06b25c155fe0a5834e91b31a0401c88d8aa435484937557d917221a2abdc17315cd55e608d8204aaef0aac8f5c41d23d555d606982cca37316748dc557382f60d92ab8c7490efd5486a908d6caadf046ca09556d8b52353aa15c609285555ae313841b0fb6556aa90c8212a41558ea249562aad3187491a538b80ea4e2aab3c0d92acb18349c9552182365482ab1d1e1290e13b2ab0c11b040d49bea3b8d6c8f4349bc3d0555f87a20d3aaaec7db1035))) (q (ReplayFast.packedGroup 6 0x5b6eb6d8558ae2f193c233571587f2202ab89c3c9077e0d22b88d44904ce10640c49098ae1f4784718896aae1b015c4aa570b8032002c06f5709828205a2b7cc2132df15c1e307880aae0b51041408e371b0609e470457038bae1784274542b87ee50aa0aec51702b95c0604281b4aa570c34a9556ff890e456a9f3c1c127cd254e2f78952adfb011c99d56fb87ca073ab7cc217059d5bde02384d6adeb1bdc01556cbad964412b79d207089a20dc348834cade341ac3bd52d78d164b5c39456ef8d0a1a241a456d9adb22c6ab76c1730b195bae343933aadd31f1468956e7921e4332b72c3e507c62d1a682c5a70b4234129eac04d27a9474e1f791d28b33359c2cc8d56adc70fe4a5d880aad8f1724b6356e18c161342104c65304115b7e1fb952d06960d24109950cadbb18342685073842641cab6dd20706995b6627a8b1cadaf08b402756d58196008a0aec30b02b908ee327823aada70104228552b8f5249eaa70c5a10b5634b2a12c009000e04622a1c54328494afea959142a19b33fc61a92f116d9429e53585a5151d41ce10a8296a0e345cc8c2847b1e5d36be6d78e38a0d71a342264fb38d1a5382771c3f5257d3b4e1e483bf069d3b2e01e834e96930f941f183e716910cde036935c865f22040f24281866e0cba13bc7f106123eca13ac27504ee3b4c139827f1d9509de13a828104ee3b2a769cecf04f241aa13ac2751da609bc13d8eca9da742fc1388f0884eb424c83982751da53b468538ed104e609fc7714ed19da209e483850a7a14e3cec13890cca7ab0fd4023804b27a95b461e883c3069d42deb6890ad216e0a0476c56d1ada23bdc13b8eecada309e413a90dcad9f119c32d851e8b0316049b356cd8b4e16ac69556cb9eea12dc8744d018bda17ac68054ffa38a53fc1ee511185ba4442b64c65b0c9e1ecaab3c7192acd5b1e2e684e8ad8b185c0f356c39eee0aec84156c18b4e342ab05c5db09e5543e1a587892c16543ab5fd0391dea066c7f556bd8b42169c6a545678c26159ab5dc5a11a25535600894d485b710440dd82daa8cb126c06892188633108418c41718c0e18b40b8880323b2130c1df875523f10b8630e896910fa22b40f2881105c205cca32520f817a1bf490756b98822384a97fd24725fe51bab5bc6070986201a3acc25d0eb20bdab5ac17d2c1a384ab59c9691c263562b58c96924690b6e4b488b9117e078416d8360ad5f093c08482f2aaeb046caba8204979b06fcb574bb3979a2ecab57c60f2a7955ce2069572a39b1a0c8e656ad8d261ed2ac5c0672b16024ab55c68f0481502600c830f281155d6ab095e906f249baaa1c2292ae90de621081bf0fe20ffcaa1414386f2050a48ac40312290c5611f80130ca60c52b54c62923f1586e00c80130231534e8dd94d30bc951ee1df8806a837506ca3d8802863307043f891c52c35050e0a182bd8f220c520e8c1b906320af40e854fd87f653f2851c60907f6034c85156a78172572461e51f180ea47c2b52c2731e6153b620994ec970b05445c25601881e18740bd960103c9530618094c0acaf595c65942a787c20cb2057c2a7015e0b0ab51c04905995a860c68e76ad1b220c0a5968cad3f14642f2569d84a60eeab4dc60927795a66b1993b2a49f1af49275697849e588ab4ac90b0ad15a4e27c812aaae7221445d9572ad230a941f48838ad1f1c64a00557386020e3cab955fb8c9e1a3cafd568d91660cb2b45c38f06590c8606981dc857f229c41c8321057d5a260d081e0ad0f0e348d5568587fa0f72b41c22b05a124561c68914ad030b34375967f8d1e1c82a60c3eb29825742b3ec01b002a0462b3bc41b0c5a59dc3a7881aab8b10843f881c1238a57148ec567b8eb659d2b3cc38f06c9571638695c4a3a347449aa55c187d60544ae09354acef18b433594150eaa206a9d4c5c9275159d61278417239559ce28e87928f471e8c67456718fe60c4c1ee566f8032002c06e566d87a649ea5c2c155170959ae38c87809b030ff46c056698426085414c54c182ae5302b33c22901ae0b42b32c03b01b9598e38a8802835f04740d7566188061024675565f92d2593ab2ec8251729596e4128d42acb321dc0e443bb85320eec14f565787323462b2ac7890fc1594e145877eaabb106caae55ef8d6619aaa8cc60b0e2a4e4a433c60b0e2a126caf7431b904a32da15ec3230636219c15e431987d20c62907d4712a32483ab28c789296a1f8218fc31f0579593e4648f5c971706045c5564d9c1e0f447df564b8e9a52a2af2d5e510f159261c68cea85d7100c7ae40a585d6029218cc87510f622fc4558318894f1b5c3c043bb807e129a18cc3bb06320af2b23c40708515916166961f8d1e587ab21c37505e5590618783dcac7f09fc86e561f807e08fa173d2f925010b8e17383b705c5533634482d0922b533448a561d8bf64d52a66d4cd085157461f585f502ae07320c0c40d03014ec602693b0ab8321e445a832aab0722d4442556f8d0a1ed2a98c0ad09a953068e8832ca853002c009809092cf17ec1f9896719e54f1e02293c6a773006c00680dca58701140218346a53733a46b787a38f8a35623cfc7a30c8a1e7a943cf6f2b823f024adc75128510986b19958301bd042eae8929b2c3e558408d8205021609840df83f90fde10748e2924728de183c48b87a70f5a) (q (ReplayFast.packedGroup 6 0x493c7238b571b3a390a2a7c0011c564a8c72186950fe61fbc19f87bb0a9e151c6e681a91c6500062938057125e492c0008e3f0d72487c715400189b60b641838dbf1c5e1da449b8851126224ec34a843300ae1a8410687f50bc20f6c2eb85cf0426370c91f82b71b92022c0008027005236ac6e68a331c7619bc37389410e06236c71584a5249e272c72387851c85372691f82b7024636ac5198e3b0cde1b9c3818dc5894a481a6e1c33f067a390c6e6867100524a3c4a0808b1b5638ac08d819b00e64a240f48de49b472134925932524e1367619f96ac9b27120474542f585ea39fa537c07f052238da17ac4751d1501fe03f8441053d01fe711807f0d620bd251dcccf072633d24a6c7ef0fe234d469b881d1a650bd61ea83cf0702391c4a68e0880ff084c3448ce519ce388c17a84410fea1fcc293866b1c5601fc2378a6e88a741e4938407f84da1fcc3f88e0d0d5a28ec73a87df0fc215742bf835308a64bcc971807e947728ec7064ce78882360a51dc3cf07aa1efc1ac8381147533963fa87f3086a57ba670c47b00b24dd2646c48d1cc9316621a924e94eb06b40d38dd8946b009c0148da289e3226492584f125e5227e2a387b2888b11fc6c842f587aa0f3c1bf844104da175c2ee829f088a227c34c86d50d5e1acc2ca8e471d760f3c1ea837f1c4638ac1ec83cf05ea1fc451a8de11c360d6c2b28c5919ce1cbc6704a35a4ee2284472845f1bc925361ac87ef0fe2332c67788d7904233c244fc21307aa0f3c1bf8441053e1a2422287f50fe6149c335843507aa0f3c1bf889f11ae25346ce8e8508de39d24a6ca3b06b20d7c6f448d79afe38442378e0c913f175c2ee84350b2a0f541e7837f0fe228d45338a750f8a397c70f83571bf1114e2298d931cf611bc735445388a6362423c8e6088a711ac2428d8c888b1fcc3f8958c88831fcc1e787f107aa0a141478441088a235c1bf84532bc6227c1ea83cf06fe175c3f885dd0b1a1f8a44fd39f247a4f949cf923d0a92388c6e6819d1bc91e5e2a587b288a7235c2228441051e0a1413684531b8648f42eb85dd0b2a00fc1e383d50d2a4f9422892cf0a4215241a5824129fa1e5c72f8df9033a377a3cbc3c707aa0d2c1e7837f0f2e382c6f48e4d1ba20d7c2b28c8d02a22d723cbd7690f2e37847088dc91c3a0d6c2b2832719191e5e1ac87971bee37146f68671064e1e144a692f28f2f3e8c44f88ff0f2e15940ce8dd48f2f0d643f7819d19ca32343e687971bb9370e2eb85dd0b2a0f541e7837f1d0e39ec7268e111bda3a141ab935e88a7235c01f85d70bba01b4229858f25764d4cb92445391ae1114220828f050a01b421a803f07b217841ea85dd04264cc404981310156008c09b814925d2389c215847f1be238547288db51b8601847d1820d0066026c22952e98d2a4bd24acc3931a39235e1478285079e0f54034895926ca0e04974857d11ae4aecb9252e99c66110422284891c5d25662228959088148f691e847308fe398291ece7908da3992743c47708e63a1a4acce2b08e638ba499c06726a511161498e3688830a4c71b8445051e0a1413683cf07aa382471184410702391c1ac8cce91af15f44ac44419132388c46b893123ae492c3fa85e107b6175c2e78213126638cc9398e2b086a1af492785270d1e1a4c7138e2f1c7611047214933a4964e7c9398e2a91af3e8c6f287f104264ba4723923d1c664e7c2bf8e2b2eb21f8a222c28f050a0a4c13687ef0426235c4978e371c12388c35089331c861a4c9748e47247a38cc9678e2723be19cc29084450a9600dc6e6523d8d4224cc72187f5247a389c368891d0d6e5dae71f87691c5d4ba635089331c861b4436786731c4e149c9678e331c5e4ba433bc7691c561ae471f45278fea1fcc10984330d2a19aa220c6770a4e12bc22057698d3e1a8470857678ce619c47395765a35e0922bb1c69123595d8635786bb0535117e031856508bd20f6193883c85b7101c1f0830108520b6c464564387a2590abafc1532bca56f2baec17b246a0e3cb06575b875a0e0a4a5c49b12954936340924ca78f0cfc9e3575986a64bcababc35311324bca938c6ad24e15d56840914506523fd2ba9c26f1dc15d462fe85510ba618fa902d205088d49369268446ac73004cb1c574f9e7a1fe479f4be18dfa2f82ba6c90f0c714bbe2f4861325de5282ba5c60303b946b62fe85ad23595d268da92f903c95d1e9aa92f91c255d1624d863103821fbc0b880e51c0e1c6c385875529a55d0e20f8814a7b71c2c9ed57418e361eac405573f87d60732b9ec07129b156c62fc95b0aaa7209caa953ed85664fb242dc03510b5062e1f5818aace70c4cb39573b87ae00ac37b83c505a5529631394a4a8d30fa4a3440fb80de03eaa41c077290559c60e196709b7b1a146de57398afa5c828fbd73701c5316e20484050806316a888cf1508fe3cea1a4c34923ee0d1a85ad11121695cde00c8168ae6b0fbc0e757338022001c07157319de609c485956fd8d0e5bf2b97d0e91de611bc87b572d8a92579ab95c54706955ca62038e12ae4f25ac276537781da4ddab92c5d70bc213bab91c6270b19582e2e9960aae4301dc233571f8022001c06d571d8d8219aab8dc04708a15c662d58d369f67133c7d950c784fe09c4863493d927a1b2a9ead3d5089d540633582af2a01) (ReplayFast.packedGroup 6 0x9c09b80271c56084c01686950886382401685270d7219bc00093b11b06084c34a84430d8a11142a085d70866173c3fa85e107b6493c02c833f004e01fc34c80b100ae00a40458851126e136a02ccd83004e00b429380590d8238aa17ac1c7040101660138059026f04dc7154059804e38ac01685270d2a10cc05887f50bc20f6c2eb85cf0426493c35c866f1c46382402b89551c8d009e22b87f5005a10cc3f986950d9a360c2a0805900fe00b4293869900024ec40588e3b0f8e36ac01382f5088a496a17ac6af0ed638fa02cc02d0a4e02c402c82f50a82382493988e3118a371428242f588ae1b3c6cb405985ea360c3628457005a149c361807f00024ec405887f100b2111419b84d10a82022c01386928a8301fc00081230d25134642697571b450cde03f80011c2e386c3e38b731b4d0bd66c18e09000200b49d886c5088a016429386b708ae01fc05880291c76391c3e389551b56388c09192670a9d00a6362802d0d2a02c40008029066e1f1c88e8ddb12aa0bd472c4337805a1a540588001004e28d417a84d080ff01fc6c18001005a49d437b83d9078e0b4c19b802d000201342f085d70a8213aa19bc001005a49d419b80d1240d0df627e8d4480ff1bdc03f837c89a336dc6d38db92e1a36b203fc02d0a4e134403f86b90ef5134601685270d9e00b434a84330fe6084c9d7877a86fb0df403d86f7005a149c2dd81370d921b3c26846c98eca38dc3578e3e8b770df403d86f70d8a1dbc268c02d0d2a02c400085e10b9e177490393e517fe135cace93c705ea4d8a222c07b07b20f6c1e797052b390df603d86f7005a149c00093b10d2a02c41ec85e107b60f1c1e783d50426481c9f2972d0a8e0d2c1be807f026e110c35c877b0ede5c145ff437d805a1bdc29380b12e061abc3c0894c805b134403f8e37042613442dd84430cda000499e86d100fe0df403d8e2f088a02c43b78e27095e00b48eb893117fa56741b88e470d3a1b222ddce271c5e1b44058837d09a201fc71b876f005a475c49885bb1c111b4671d86d11c5e00043e38e27096236aa368c445016200045fe84d100fe0df41098e371c7609e434784431c110df61be84d08a83019c99644d19c5638bc71384450fea1fcc109854109a21a24357866b0da238ec2578a828e0704b4ad046d18fea1fbc3ba872089a3389c00084d1095e12c43688e930f8e36da368c5411c4e134425886d089a338dc22284d10e0602c471d876f1a4d13462a080010e761e043e38db70f7613446d046d188ae17842eb84eb09a3000496e8dab1c12134400082791b06019c36847bb88ae17842eb92d28e77389c3af80b11c6e1a7c96547038fea1fbcb3f46d1825a4d72367c6af2e0513462688e268d9b49a4b8144d19c5e134425784b100021a4e6d587c71c7519f606680988c8314349e494a08a83115cb8144d1888a000460244418016001c1b7819685eb012439d40b188820bd490380b109a211d42378e6489a336442348d888163110417a92070162363473084811cf1111600085e10b9e134c3e384d085eb0bd434480010dc21b7c35784450f8e1df2222c0010bc2173c222927509a511162f085cf0e32135a17ac445088202c417a8d96888b02c422092591b2211ec73c44418882019c2eb80b10bc213aa220c001278902c6058837d9b0608be00092bc816302c409bce3700ff084c3448ce480031104000828700fe1b3c3608527026e08bc6c98d96845f121c22241379b123234737407f9c5e000409b821300fe1a4c320407f99ce0004141828704da084c1be867d0d9e1b0422185270cda08c4117807f1c6e1dbc366893123ae00b472581a11bd501fe03c826d0da21c0c03f87bb1cae392c72e8dd10ede15023ddce271c8e390c6e6878510791c0e03c86d114ea395c7258e5d1ca61dbc4fd46d1886a173c2ee813d0046408c1ec85e10afa4a4c3de810d160d1b3e09b8e2a805b00b47de467d8cfa1a3c71d467d826e000410986419c56110e3fa87f3086a5c721becce7026e000414182870fea1fcc10986990a4e0df42218e7f1d2610d4347866a888700041438283026e339c34c852706fa1a7409b87f50bc20f6c2eb85cf042638ac7238e3b086a1a3c927437d86fa1dbc71b437d84da110c7258e6f1cc21a7473a81a11bd616241be44438c8200b4257844323ae24c43688e36826f110409b8d828cef1524b95413780020a1c71b800104da1fd43f9847b026e10cc34a926919c25dac368466f8ed238fa09bc0010506388c02c826d213e04da03fc57f00fd04de09b8e73035a069c0d08e6b1ba637ac2a5889686fb1fcc3f886bf06fa1fa209bc26d08f61a7c02c8da480ff1fcc3f886bf0fbd000670484411b0629bc000807f08f6015c928407f8002226449788a110a2226c8eb8a6f0d4201fc13687f30fde04dc6ce84db8a4e136c3388e42826f19bc09b44db9c5e123433b86cc826f5d9c09b848d090e399209bce270d421b3402b802d1bde022c27f8e2e800329bc00080b1891a38ba000c26d00fe29bc00080b081d321fc0e540b18d42015c26d820d1c4e19cc3378e430d9e19cc016842b126224dc8eb88511bde4bec33e808b094a14846e68049067a05b409b883501d202c46df87cb1b5519be3f987ef1b390006537807f04da1fd42f087f307b6175c2e787ef042610cc34a80010a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x10de00087f3078e1fbc1ea8685086e55ba4dec03d2489269e32787de8aa3144c2d68550931f07742a98555008e1a44263845091b3054c0e548978e9239b2428c3d107860d1a284c509210120f600780c32da901665f6839917f5015e02c80568f77003c34780548d37003c34d80028f2f002c95647239a92209c67f46c38d861c8c7cc84af1f151c8e25984b722b51b0e8c38fa1096245a2058c90711ed003e00780b11559199e20e94208cc7188c409465d8a96491a058c0b114c9195620d91f88baf0334166454f87de56f22a0c4151c2510ce81282e38caa09bcaec424382120bda045c2bb220900861ec86c2803b11cc2468f10801f003c2a04017ae624202007c433155a003c17180170fee007200bc433155a003c12180170c76225a00bc433155a003c17185d6801f00840078433155a153c41e85ff0dee00ac04580168baf214452b401d803a214452e401d9042294a00bc85114a5003e52985d710a210cc55682430c7618f40108017001e00743f7944b2376038c0014655a15a09cc86e45d78e9200822ddcdfb03f90bee286815305f62302219c021016302c421944d982da0772268d1ab2e5110de3cb8346886b440c874846d21ed10ce529882715a908be2b28ec4826f03b47d44021886e10cc01087f1026e08bc30596e10dee2862117c65d086904de010865d045e04dc5564439825e000a117c4d1045e008453a800f086e10cc00e8a6f05c6136421c86d301c513663008667078a4762268c021045e134437b87f114311346331865514ce1c9221cc7f10c4618f433186550e4610dc21991bb09b238e43dd8ac114221bf45424435886a2ab2117c021045e18b41718aad112e10d621a88d9158110d64148abc845f10e411780210eb600842688a75155a165c21a89bd13b617bc30b8638886b18b421b843509d6039c48f8969143a276c20896c489a310e40108a750c4610d400b84370bae13aa21ccabd0042263c26884390b76295a268c82b159e10e621c84d0931f263c55e89bd155a003c00e88d91b0203747ba80b9150523664148ace8ccf1804045465d804229d432e863d134d19763118437086a13ac00b84d10baf04bc31e800301150a7606891fa80432af414e865d0cc61d7421a84370bae008431085ff0a9e13ac37b82f1005646ec7178001086a10cc7158dff1c4e23647044021955a208c556865d0cc61d7453e85d70236140c14e86550042005c21b843313c6199cb6e8aa30e46225c313819315421a960be90368baf1974331875d086a10dc4c7810909d618842eb8aac853b1a9414e46c380020b3a352c6c30c421a9455646c38cba198c3ae8437086a13ac08487ef0d8646ec300889714fa07fa55ac3ef241d2ac600083d9078e0b3a551c4370866183406c84d294fb10d421b862f022e13aa53ac24314df29945564a678c161c8a333c4370866199c3058d812c62134a532ca53105e2af2530c1a71fb127ee2f789fa94975d34ae8423d861208f251fc47b1e2528d6ade8153283128962d088812e512866015935094170ff48ec49a78382269a502c17d20b128060aa975c93f718e4487818a9103220431c49ef88225d1a4e7c151036502c621a84370c5a02c24d5c54b03b9269e3f895d493031c54a37495587fa1c5c402494d87fa50ca4a0c21d20f520f6305883c8a635744a1e853092775ca40be960c925f033ca1548e38e2e4e8a46dc60d019e0772462c3ff03b922b67798eef095e3be244dcf59208212c482248978fde06fc30791ba90ff378c98d44d1886a005c21b801d0c5a478c92a424394a6090c43f862309a121fe3f4885195aa2084567483d886e10cca4b47e98c024d1a3e5c293047d16ee4158a52853b1f2c560829d15b1090e32a85bb04851b262fc9746887318043f7843708721b22361c017001e49f400146a98c023d2a171c1bf0c06022a14ec81d159d090e3548a3f0c42090c301863e84871aa421a84370c4213ac4d586c313020f9407385410e5a005c007809303fa07a473b8a19048630f496d8a608487101443a8877115a232c17282e308520a94121838b073a0e6450089ef053a2892361c3e501ce18843548435086610e40fc812f139e47ec2038a610bf21b0c43a89692e520784b768a668d871aa40e695bd02961b0a364c1c10d911f2e55e881d15a91eee3dd8a7d0e02282a3ddc6f90df6281239dc61f0b191b0e3618a648da343f483f82bb1ee51b0e21984391ec51aa635484350d8611ac23e90f68d871aa421a843321ce11c487446a988661aa436146cf8c021b3630f863e8d9318942f246c3886a43e2354d10108d243aa22fc6a908bd1a962eb8a4b104e2b1a2ebc82f0bad1a4e31485e48cdf00e492646678cc6197432a86670cde2a8c55a8ab08cdf19bc411881f158119be563882915b1175e4118a5c8b9f0fdc0b445bb8cba1b622a7c5ff297d150631089a68a4f121cad4450587ea089caaf91be89b70c241fa945a89a310d421b80b0888b02e4a0e422f886a10dc317822e866f21e4483852e845f041c2754137886a10dc54184fb0c5a2af4058c74909d1022e3f88623237501fe32786590e4901660aa81511675015e5f48153166d014e0298121091a022a016d1d928de180410040298eda4db2000c0011c5d009e7158e470abe38ca000c02d004e08bc000804d0bc2175c3528094804f) (ReplayFast.packedGroup 6 0x289c527821904260f9c5068a3705d62324465896910ee25849eb89b907ee0d3c3ca85530ff6155c41086f7262a2b422a9c5b70bda48d455481f713ad009e0f5838b023607545138a4f004e154c2cb800d00364b6c06f855503fa179c3f485568bcf046c006801b25b6037c2aa8621042e37ec8f5863f18b6179c3008b490852232c43b8a0d295e26e22abcacb10562ae22aac3f72e95154e853810a804f289c08d82190426009c103810b07ee0d3c3d78e1c804f165c2fe80270aae15542e98657001a38fa013c5fd0b2e293c0f58a2703aa0e2c32b800d06761ebc013861f0a26154c71fcfbb08a1009e2cb811b1ec6197c00a86690fca28342338acb1532009c8e284011eba232c468888910ee38fc9eb81f7137138fe70989d6945f1fc421091c4944f07541d381ea936320bc55c41d583aa293a4cfcfdb1e9e0aec7f74971933e26c451341d583d60e8408d8f630716283451181d50f7e28bc4eb84071eba23244b489710836105c56894ed143525c64eb840712d25ca454c821504320e244b8817315a207847158e3e945f10640fb8e4b2049075610b8219145e2b443f8841b07ba392c0ea8fc703ee409670e8aa89f8f195c33487b5023608144eb84071eba23244b4972915321f6c8d68fa1223d28be2048f5d119225a44138aa903ee275c4b894ed082e286a511ca2b0236003400f801b01b6387c4dc816702a23d3a4b8c11b03fa392c719496d883e085410b897090e3003400a809283d729ac5069073001a00540498131026601ecb348215042e08645118173149e25b40fc81eb05e628bc1c083e314362aa451b84050b560e4c4384a2f8cbe195c36c82150426286c5178aa90b56420c7bb8fc7057642d43ba910e945f15fc2d9496d82e641cc0068015012604c410a801f0432064c0c88a2f07021efc9b287db1cf2275c4b68ad0945f106c4eb8a2f15a121c64388428945f10041df83e3001a007c10c82132c5e25a446484291042209c1cc8acb155228ac300880703f60d1c3d7816892db1874b17888912da55242764a23944628ba811c60f118928be10a838506b228da511d073001a005404981310cbe59a432b86d9042a0864511837f1c8e1f6c1df8419149e2b44313882710422aa45658601005a18fc3ba857b09d9288e32f86690fc22b9c52789d7146e0e4c0bd90309443288c5108399145d0d66811835706b240c21abc35f06ae42b2811d0e506ae40fa7ecc53709993db610a82131eda3a5c1388f5e9f432b2c7d08a2a9f7b04141794fa3a0f63bb413890ac9f431e6c5474f63801a005400d81bf01b6000a7acc71f07fa5be2743c9e902ae26624d8c15113613a163e28e169cf71e541964e79880e10244ef4e758bfa1b324cfc15302aa267a736ce6d1cea40342408ffe9ceb11bc23a90009cdb3ac475784691d6526b6006801b289654dc06f499b933602ec4d64e6b8b5228d2730c00d0036036c6c093b89cbf18047dd871528a1396641c8db294470e3c1c98a229c9706fc3f783ff2389391e32f82150cd208641bf838508361f7a71fc0ed143538ee31194949c6720845654e2b8fb64daa711c3bf06fd387e4dc80b7141938765278e1b905a2b2a70bc3012cf11bd63828e1723f217242ea91d907861bd270bc3bf079647642e686f49c2b2b649124e118fae376a706c38d2981382e12792169c1338247629045034e3f5a704ce091d6606847fa4e09833a066c7824e058022001c06e4e03abca46d26fcc71f280137de2fc815311b210f443d887911f2241c25d85c50a5d37be15993da9bd717c4afe4de98d0a477a6f2c7d70fa219aa6efc61726ed14f630597410fde0704317894b0a2a126c27792a51bbe370c29e880a9bc30ffc30781612961377e24d84ef254a370caf347bb8556479417991c30f760b326eec2ab018a043ca404ddb8c52204a6ecc3f9100d37563118601102e37148fc45318bea055c2984dd382fa56b26e8c7550e9e19aa6e4c6b10f2219aa1abc35b06ae42e21acd03f06b240aa4c2d5751309371e033812d267d371635b91d90dd605aa372c0350dc9370e37586b90cd5049609291a5039d36fe30f938c865f185c19786389b7318b4250874f09dd36de3f282770fbd36b60238fb308aa36ae348880a801f003cba24da7801e5b7a6d2c00f2a01368e00796e29b43003ca964d9d801e53fa6c9c00f2d6d349e007950c82e3003c0b84ce7801e5482670c00f2ced1d4e007875292b7003c4ad4c8d801e56d261ec00f2ba52ffe00795c697fb003ca1a4be9801e4eba5b9c00f2b3d2d5e007951c9677003cadb4111801e044259bc00f2a0d2c1e00791ce95b3003ca0a4ad5801e518a02ac00f00a92b3e0079460958f003c9bd4779801e1de20c2c00f03092b0600794bc957b003ca684aad801e52ea551c00f23cd2a860079456950b003ca2340fb801e03ea541c00f24f129f600792688987003c261416b801e05aa335c00f0cd5008e007802294eb010403684670b2624e42284a6f8d3a19c436547cb807e1f2a533c549260929962a4921494bb04c40f4958a94af01042274a53a4760e0c13143278002294c7018e05064e371a529d257064a0ca46e84a1d80d60a349ac4a19812600f40ee489f8fe61fbc348889e942301ac3278266804300041ec83c7059a4c6401049e3807601b499749db800238246ff82711b05)) (q (ReplayFast.packedGroup 6 0x181c6df4dc987fe5c1a6dfc6850d06200a0cbc00b000e065a6dec03f27850d9e1b78367029136960e18aa12e7535f69d884d497ff305c5fd882b18252ff66738e768f77105c15582f304b61fbc1fe87bb1542070cb2047bb87fa1fbc20b82ab2e76486c3dd4bcd9fee066c783408b81163dd244bc1c1112d0b7e20582de82df17540b748d98bea2362293c47f0a4d2d5e1e4964293cb4b744f24b3b882e5aba543c2191b91291e3ba91cc947b16b46df45518bfa154251bc60b2e81288634292968f971a243e54443842a110a50dc0011af9284e0008dfe85c3104c17042bf87d20afa0e8c3ef03a1280e0698b5686bb102c1ae49f98fde54f24fac7ef179927ce32f8bfe875f0f5ca714355875e0d524f8c1c3281127ae20f948c84c3535413049e98c4e2ff24f3d06b27a9279635d971093bf2fa46d2491587c224524d6c6832bf5267e0df937093371a0c6de428180020a024ccc3fd2b89261620d8b3a92a724e485281c50386118c41e80230896492248dc629245a37bc6f248e38c52379440b48c586221e4a422d3f705a12006313962a8ccb4dac3ad8def15b1175e155968e835f0ff40d7455b81a25512191c7ef2d090b5620f83dc854f0fec2eb41f18cbe195c36c966883b3101cb43818083af0e3418082a6835f1c5cb7c419187fa238a09bd1c1039d024605c8844803f064400f83fd026e046c10b821301221c5c16a946f1cc1064600f83fd145e06420b7c5db09ba162a00fc11b001a006c00f80df01b6075ca9b811b001a006c00f80db1c9605bc20f81370123024408d898482df046c09b82050236003400d801f01be126c06d8e4b037e07640eb87ef0cca197c51781f103de1d748ce85e4803f04dc08d801f03225464aba816f145e02420c8c1372af105be1ff8206812306bc52c8823148d009e30b9238803f046c0068015004e024401381370236003400f82130322183c303899b04063db44f289f30ab60fe4400816f1d0e267a0c8c027026e046c10a821704260644462899b04063d3c7af8f6d13ea27ac4f289f1133213f44a980e70ab60efc1fc82f313d2279c1918ac28ab728bc4d64191804e04dc08d82150426064410382051c9610840f789ad1eda246c08e8ed91d9a09bc2ad49ad93ea27ac41389f8832304dc08d8207026e046cae18e4a826f046c00a86011406392c1ff8137289626b40ee81f70322105cb3e89de8323280c1ff81372a6e046c300944b03ee26b40ee8a4f1c9628840c88e3b2cfa156e08d8015004e156c71f49df804e156c7a64191803e00540c88401143628f44ef8a13150e05ec05d8f569437288451b89d7141a597cab44137949e280c7258137083e25c209bca0303ee007c00a8a031c9638cc20d8191023659f451b89d7143605ec09b4e3392e2293a511c341074d280e5118a4e9337280c4cd4a239c66512c5118e46943f10242028a1e9c8f38cca25811b1cc21fbc7b391c5004e046c006801503fa024420c81ef144238fe1d5928694ef26e453b8a0c9c6b05447a84e3392e2536c51783fd14470fe45114e0b81da2ae627f91a72a692a6629b926492e32b444128ab8908b377c07688448f6b0f942fc81cc8aab0fd41a34553953215543da89710aa62b2a510c393146d25c632b800d003e19a410981692a151ed62aa8a990f6a288491b8aca8f6b195c006801f0cd21ed40b391ad1f4225c22aaca99159648dc1d38a99159648dc006801f1c6625840b48e0b0aaa0eaa719c6570cd225843d94a03816e02e45014e1ba5525244a8a4a9993722b2c54c8dfb0aad2a6600a801f03262a641c583931c8e28da54cc3e51532275c268c40709a125c64b88ffc9c170864109934a8a6314342984d7f8742382a565ce3315a1154e2fe85ad1e950cee1398d7e83d7386c2aa81fb1552155419d85530cae19a43da81eb074e392c20d85e7149d29ae30b9234944f38d451b433b9c3607ac2a9833b0aaa0d040fa83a111b607ec00f80150322275c5548a3714fe29ac0bd84f5206d155670d855303d60e2c2aa8a4f141a26e41f18a2707421ebc51b8a8f08062a2e8e095ca944f293c4dc838b1456289c1f181f903aa2aa450d818b080a4702513c9b9149e0f8c4eb8201080e289a2aac1eb149e386c50689b9159620b455481f90aaa275a517c1c1145d29de1f291d30852232c43b95cb151654dc53b4e1f82f65d7a70dc0271315154e2a98a4f004e07ac1c58219042628344c583e303f207d40ea8aa91372286c2028429119621dc8d0818b029628ac1a783f91c35387630596628aa7154c4eb4ac3880a474a2a9ca4f004e07ac506898b0aa607ec4dc83e3080e0e2c513c4291192232c4b488772e52572c54c8a8f12c316b473a455587c6101c1c5882115a2188c8e9842914fe23244658fbb12d221dcb9495cb153216b45474553955208049238e1a8673596443542eb85ba42ca0eac215042e10747de41af905e209c561402783d60e2c0ea8a27149e009c19c814b02363d8c5068a3707c60bac20188c9119623344b4887710da154c0e98961146e005400f819113ae05ec7ab81af03c1154e70f81c91371009e52781eb144e075408d8f630716086410980270aa60fe41a787af141a28dc54782eb1196233443b886d2b9626e42aa896183ee28bc08585e7904e2b422aaca3713ae05ecb808a6a8aa72b2c0f5838b03aa) (q (ReplayFast.packedGroup 6 0x339270ac42b085a04ac24988ed10c137163f685970c3a20846e28a910b5a368c54d4dc58376165c47d842b086210bc2f888c110ea240c296879515762b34a259247141e4bc44dd48fb904a23ea6dec04112ff01b404948fb90562b345698dbd28de1bdc923879514da25fc47d8e15152237144b08a9a9c2b10ac218842f0be212e447b89070b5214b26e2c3ff187a28e4a3786f7248e1e546e28a91122e07645164dc5885610c421785f10b3612e4058852c92ff36f40fd897e9b7b23ec4dd8dc50b2e368c54d85ad1b25368e30d8bfd24625ca247dc42b1b4627646de860103ee07e44d4897512fe021441289c11332267437e80bb11f525fe27b84ff12fd36f641589d91b4636f2463c8c711a1368e4ec8da303f226326e2c82b104a37145694dff817a50749784dc58c461aa4538863f0bfa37126f2c3e5073247049aa4dd5879a0f144fe4dc5952616a46e24dd1883e27f26e2c9bf066e2a4a6e1c1f7138124560bf89149b7b07dc4df4da58c0218fa6d1c4ff088936766ff863e9b272a4419bc42b08620cda469c42b0862260c19bc5f502a60cdcae5484991a62124a3684289a4f37ec5694ce793b233960fb89ba958f2b1c486856899c323e42604c9d87fe27f2222c42b085e54d42fc84448b8f06ec218842f0b8e222c0f24c8d8c3a204262cc3ff187b106c4fe4bfd886210b40be85688a6b020c1cd81b68a6714cc2dc853497d3074cb51816c96eb18b4aad4ad9ac0e2b645b9c82d104e35d256cd60715b23482163ce311ed50a06163828096a71acc2764b37810606d4ac8812a95b3207c6914ad58612514c1a783a128052b4620487ed054a0f8c72c4acf85560f0418782cf238601140114acba6aa561c70b4ac7885e10c44584ac1882e524a55ec38f07263262556c07312c52aa6300880a954732cc6a7879b1ad92a860208687275a24e499d435d87ce1fac203839306ba4fa22b1c7492b75157e2b1855f20852a3e3109386950b410c826855f208d29fe53f815102aa2dd253fcb5302a6327253bc6eb2c79296619487a18f42088a527c2851b791eee34586ed03a9003600687ba945f00346d248e3801a238a48dc00d123519960068664945700345fe4953801a254a29ec00d0a79289e0068e14943f00346e14a15801a3742506c00d1bc9280e0068dc493fb00346ea483d801a20f2007c00d001d27e60068ce493bf00344ef49f7801a368a4fac00d29a527a60068d9293af003469349c7801a27d20b8c00d02e1270e0068c589373003467349b1801a33823a9c00d0ea5256e006895a93470034646498b801a30f24c2c00d13d125ee0068be892e700345b94971801a280a4b6c00d130904460068110923b003459b4871801a2b623ffc00d13f11ece0068ad48ef30034567466b801a2b1a334c00d0ef1197e0068972830b00340c24657801a2b022f3c00d1579154e0068aac898700345514217801a2a8210ac00d150903ee00680fa8427003448e41f1801a130a0b5c00d02d50756006866a80470034011406180c24bda0d7d30b100d04de1e087ff0f25007e09982cc801b293c0068553026e09b432f8657042a085c10986db08660eb41d5897107f209dca3e94e8802b041c103400d949e00343348553035e007c09b8015101a10242f38a0d131607ec09989b91cbe29fc1ce91d2802b154c00a83f9035e04dc1368213141a28ac00dc397043a0eb483d4015801a154c0d7801f026e54dc00a8a0d14fe2b441f18a2f0d52275c554839d23a610a44dc88c9037e25a48538a26802b0754202840712da28bc4e1400d8aa606bc09b866903e209b410a821308660eac10b83ad07f251f413b85e7001a1fbc00a801b1b3a41cc0fd87b3122e10041c5875f14ed1ece2a981af0cd2085409b821303e210cc13683ad122e0eac10b83f928fa09dc2f3838b0b2e01ec00f89fd12f607ec4d183ef146a2a3a334c55320e604dc5278669001a154c3f781af026e09b41d683f9042e005410a821329d2006c6ce8401075609dc48b838b149e1d7c2f381fb14ed19a61ce8fee8aaf180c9a3455383e22b2cab885568433067c0d5903083e304dc136865f0cae1b7a0f5c19f03523af209bc13713ee07ac33481af136104de2a9813703f641ca09bc9f703d6154c7ac8213042e0ff416681af03e25be437b802b04320c8c1c58401015a293c53f89b90bf20f9409b4669a04a154e5658557149e188c4fb81eb042e084c2a990b9037e0fec30196f9059a18fc0e98871214e188c32f8657042a085c334821904260a5c14d83a70eea0d3c40987b30b5a36da4c9c5450b6107564e384091cf2287c0ea8992938f25ec52c84150826271c0ea8a14a34f05447f151a1a46e0eaa88fcee904fe434283ad075223e433c1388f40a23f09fc1398ee6a1cb0fe43dc50b983f6154a0ecc3e103b1179e52785e7155126c652789b115512a2e1f28a8aa16b02f4a8d92f0a15b033cab250a78fe2106c8e245578aae293a565cacb149d427e3a49538a0f3144c2d6858ea0e7007c4c5503f883a0c8a7f7c21504263e8a7e3c22b27453ef62fe93469f43094408a82f69edb182c4054f67a89209944094f638efe1bac3c04f5784663682743c29f007e0a6273ac13900b620ca002c05b01360012730c30f2915392e02093c29c8f24e44b54e3f8a2a252a719d21d268d37fe31281fc9bdf) (ReplayFast.packedGroup 6 0x2a42481c1bf277a529c25184c28303060447d85f291e7144c30487af2c5a058cb09942a91d71f740f848c3a6ce16520c0c1810be5159e811860f2c2a37220c0c9bb0ace06045668ad314a220bc7ac8aba911710c4a3792470e0a07c4366c7431c21199627385948303060454d45678be614b64168a50886329444178aba86cb236c1024181937617cc1b2818087730ee44a5442daa6e2aea0c0c5f3030205f4094820502362724416843113b9060629685f3137604a40c0811b040a0d96528882d105e209c1b2837915a50d9655f8dfb15ad0d561aa8364830306044dd842d0863159c41389d903ea0de44ca442d885a20b42b3442d93ba07d44c843b98a2e24720c0c42d0862184c2b48913111606ec6d181e503020ee436685eb0bda269452181e5082258bc5698a551462285c52083ff146e19922f9c129155514b609488c30a5a24344da89d30be623ac557812910422912475c52111d204a421588eb148a28a4204839902aa23cc465890512a614ca479c1291eba360450448e987fe183c6d690230096272c22a868d1b9117ce09488c3121a274c4da852d0a4215744be88e90be217cc53d8aaf025207d44c389812ae923a6094842b086223a4481852f02aa23ca4bec129085616bc733459380da5c5c2c9492380da4aea486c52d11f7209c528456792fa2722296c8c30a5a270409489b50bd2184c4618997085610c42168e070f7e159c4868843120a248c297863902aa26844c189bf07f20c644d784fb11f5260e09489b5105223ee6fd89b68a5b04a42968acd11f62acc4168a5a91f723ec09489d3105a272247dc8fb105220b46fd8a4892fb07d44be48fb825237ec552882b148923ce51488eb8252042c0fa89868a5b10ac21888eb0c2617a447989e111f614b44a9c795248d23ee48289210c7223ec5448981158a20bc52d48fb89fa07d44ca48f38bd2184c2158431085a491ca3783790f2a1a2c2968903121615a40bf896d138923ae0948ab306f2274a461c129086210bc0dd8da30c3605f45fe89131086222c0f283b9118617a452248e9886210bc3f686191181234e998933f2045231e2318092825304a45284865893a0752366c431085a2b1a308d5990db1124e30f9078888b126c2ff91e3213e54cca1291fb1c7a4cea19bd24707fe39f2094c3370b2e04a453681f903f6276422289611b250cde0948337150217fc53681f913b21b34222ca9b088a368a19cc93912a6040c21c4129866e2a0409484930b2e29b44c68611159a1c54a25953728de283c1ef83f9137602dc516839902a2021419c81b68c23184409488211a4d184609485ff0926165c30885ad1b2606fc24d85c7159a219454784610aee1fcc3fa85e703aa3ed4343877690cb1d244108ad28c23124c2cb8a9b1b4627622e3c49b0bfe1c54a8c96e1100612ee02391b089270cdc71986251f762a02094c33702524b6c540412994da26342cb849315761884280808519ce385447980ad10ca04a407384bb0bfe126c8fd92d525ca4a9471e8dbd143e35dc6c89241105652940fe9247147112ee19b8a8089270cdc5408abb09264b6c2ff8825105616c4569800f1599124e96d81f712c2165c6c94337918e0cdc24986031e95124e24985fd152d124e47d849314d22a342d48e5889270cdc46386230c7e180c2498961152223a46c94493866e231c24944b9906e4fd4ba544938c461d249548e190c7e5b1c35e9498866f231c7de8336888b168c54d4337866e171c46384a5085610c421781f703f2124c46985f11c2e111427c808519ce23ac47a8905097212ec296852f0dee02ec3ca814b02aa26744d093df13ce025c78a45c7866e231c2e381f703f216a45398d9d0c02208453845c7866e124e53181f703f226cc2228982866f0cdc3f68409092618444e8861d0b8e26244c145c7837610c421781fb136617e446085c710ea067c3da498994c6231c22285571365184654f861091d316a4536461191d2187430885a9135123a62d489cc8c230f940dc85f10fda10c421788c110ea56f2249c33708121fb447d8611151a275430e8e59085617c4218842f03762304481852f11d229a421681fb0b8e066c4c484f90925184619b88c70c22274450389b314c607ec4c184f91306298c215842d22b645cc6de80851e5d281e30e81bb0fda10c421785f9118221d49788a072896208454946118be20cdc46389d91b2618444108acc866f2a5454f89c1066e16a45394a9f8c062a5e46393468c23180c0dd842b086210bc1ff92470f2a39f42968e6912062304308863e918f165c67288c7152e2a7c6e18da313c1370e54b8ce51b86231c6728a97153e29cc2cb8445132a368c0fc89e0953b10146f24a97918e165c54d8da3152e37ec4ec4a9791f6165c4638a9714d22a744db8445131207e46d189d4888b13e42224ce7885610b40428492953b071c46385971536368c6734a39953a368c4ee48c799ca2b4c2d685971b2639e491b8e5f0b2e10ac2168f59131a29b45668a39010a13e41f384030726124c46384289eb3491ca37868b0e0a28349544e7991f62aea72fc5ad1522397c0fd89ba9cbf165c19b4d939b2626ea72cce59136d3716227844d000e5c5a4bac44d20d61a4440148d391a625d2672cdc519c9396619b8a8c9c2f0cdc4d44e15810a3852672c9d914da07e44c684f9088a)))) (q (q (ReplayFast.packedGroup 6 0x240b6902294f70fecaa140c5818a29ea546c71d0f712a0638b91c294e7169c6ab4a31861e0c8a50bcd4713c334d421e8d5493670aac1664361848a0d824a1c79b175921363bc8fc713bd207e594881f164d20ce58e84fb16491cde358816a858f3e947d4819b1d450aa64388c02841f004c003816c839f1d143bf411d817651a2075d6bd1ab1014e1d881cf0c020b1ca2580530e2a2604401931d0c424e4c4c580afabda3ed2029c05303fa073c16383b10c0202bca2580531a26083c69e82a923b20efc1e180eb022e1d3408e40eb9a7a285c4d980eb23a62e32154c3b1039e0b1c590944b00a602bc689820f0dee285c51882a9022e1d34276896b2c450aa653989b301d610a48e988cb169a229ca4f420f839e0ec431086010c7e245c2d8411dae4e0bf2075cc3f1686308c60d85f9153902be16385bb00a7344c0e782c70762512c923946f0e0a1884300863f1522285c546859703ee1bdc1ff81bf0ebe1fbc590811d13d2150c2a587450946408c056963301be4cc4012869913c231241f18f5d1192232c4678969114e218c057949f02be0b0410782a915022a4c940962f2ad2039c075817509da20ec41986b312d622844a1884d049a1cdc868911f1dd2014c8654a93978a27145e04a819a7e2714697411da48e51bc38787b9142e27843ca86f707fe06fc6248f5d1192232c466896910da2a4c54094ed250255a46578a95015a0474b079022952b229c3f7815f28d20a8c0aa81af18e6105c66d4a81978a2eac5408bc8952734fc6a68a8119612a463d785b0951b1884a37870507fe1d2495489c715131ac43bf4a8181760554a34435587320544aaa42c79abe2a040fe8d130762073c1aa8a81139a126c31086010fde07042f2800f1c0e039435489990f1e1d5450a92650a3e1f941638e3d00164a62540cd1306aa0ec40e789cd093618840df87ef248e1aa42a185b0940f25a41f08a0686ab0d546af4a2994060bf21aacd1306aa20945144a5187421f8a4e6c8251acd0d564e68d5e85cb10140bd835505ca0782503c8c9073210a24e6cd3d1a2627344128b211a26281c5c68c7b1c162f3a503c3b1039e18045c68d6718f62ad44cc8c4893b317e46f249cd9a2620941d881cf1a262c846b3862106f227641ff8c3d179e31ec0768ce3139a281c1aa82e5910e25a43df88af11920b944094a398026119a0e7c1cf1ab10e1e45395cf293d06f60de830315a1073e5288a39076254dc1e283df077e182c38a88031302360459093932a2a3ed405680472532262c3178387039e209c5c88bd118fa17bc54096fa839f2da45dc8c5f0bde073c540d2f91bbd262e24d9241131528e6528820707622c846898827150228a4307894d14712a061d883791acd0c7e45383e1080a0a9418f969094f7034c0114a7387ca0f845ac4a71861e008a536d1e318bd29a60aa81b2828b0514b014a6381761bf41614a5b8e3a1c340ea4a5586f20812528cb212aea29444ddc9bb105e209c6b14a51840a081c1bc83b09493105ca3c409189fa0242522ca45195d26ce20489b282531fc43188e3f025129163cd8d4a948720ec3264a41883e545251ccc7b18922f3c0138d3c946328c405d80b9168528c661f80b716f522ee1aa81e10f7e221c4b48663115e2324172c72d05c90d56203839302f60784443888512d222bc45d88c906a90ec61d88d64945b025c13a4a29a3c6359a50bc399195d283e3f9921a87630ec468991e314112786204840717a127764388e068763344c1d889e113b9035606a8e74800b0354002483f81aa20fa419c0d51065193606a864c9077035441d483581aa20d24f0c9e1038e07f46fd8a099042359a4f0c9e1164227641f38821179e359ca8a841b140e46ac4e64a078726338a4f0c8211bf607dc5c849dd93aa344a4ecc407080a2e8a4eac82b1abd274e29b894a939b31ec4e68ce293a34b54a2791fa939b10349fc49cb810a13e475949c9817213e42d48df6938b0214b4949bf881a05ec0a997488c231a0c30843b18762356c59082052aea343c4108dfb1ab90ebe20c9099075e26e42f083d92b5d26ce2028c7c87630ec410289b31bf626fa1d8c2051a2a0ec44178d60875f26e41d784a32b5d0ec668a88271bf635a2172c3b105c9270620282a5276a3d724dfc829105a34424ddcd17104634424dbd4ef1b6d26d6073909e9367207c4168d16935f4be40c549a982f60cba4d2c17b19c526863bc8ace933b1bdc85a499787fa27f24cac70121692646ab992348be70aac6fc4015802a38c22b1c629077e0f148fc94cb11c510c631485130c0e1fbc40191d90f560efc1e288e3299247e2217c3fd1b0211348358691100910b6348844c81ab294406a85f30862209ca8a8ad28857181c0f8880281ab17cc218875f077e29444168acd085a2a0406a84f514d903562f9882715a620b456680d50bde10ac21785631bfe283a4c6c0bd1313338443d4987856226e24c1c6570ef925f6a3d95149037106c3e9881a92a71464a81490d8fe247e44a383bf0ffe179447dc6ed23b11bd639e86f48ccb50e428986310cca2b9a094c449089628541dc91ec81ab04a406a8aaa8db707a4276452d8c5606140f940d581aa26ea0c0c6b111161b6a06ac1810a5a2432063c0c701aa008a445c6850d063722296c1810a5a23ec2d08acd15a6222c54d490d8b4e) (q (ReplayFast.packedGroup 6 0x16963d687a712f626122c2c7490dea18a46ed96a91c220efc4e38200824f18cc0938ad91bf620a21c3c421020e1d24a3b8b74824f16142d28127104e321a093c585104e169431581c10c661c8c31a80912346314c1c380bb031a38c410380e7021a044ca37812711d61bdc53985c08c6b209c202810703ea38c45cd8cf1072618d48e98c528c6b17ac413882f1ae618cc4a6890f0c0e18d46ab85b5085e568c69b45a58b0a37ec2d28a4b905e320a2d2d0b9020e2b9c0b98e3103ea37ec2c28405105e30fc7038b971a8a33b43df85ef214e2b2cad98cb88b0b31943f7862b038216942c290b914960ffca3792470d1633343828e1708320634718810d0226528c4758a0f2819385e3198387234533362c290b918f9292e9e785858b4a041c0fa8e310b0a1c8c2f58b6d0372292c48b8aaf074e30747278875199a104c6658c351c2e3262666c1b9199a30dc64d840b1c2f0a941f7942294971c8c2f596c11a461854b7386388b0b041c0fa8c3f1c0e03945738cff0afe16142c485eb1496385c30394cf02e1385e71883a7155e2b9c703857f2d82385c7e44a4b87f2257450145a5949642f463e871712aa25343be86070e8a1cfc2a985a4a17b0244083862b1332381c57385cd0b1213aa475c60f0fde144c2618ee9118623ac2b350b986f24f3a60ed2f126aa3072487cb9b1ae625343038a731aae18e448795ca9c2f1efc0738ae702e615fc70b85a7227d429e5cb8ced189e0e4c8e94c9587f21eb44024c5b82a63252525c1f50121249695487d119c10e1e0488387186a292c05d8633124a316c1038c5fa8de1bdc67a89c58b5617044e24c5b901a29563198ad8924b024462f8387186a292c3198c5b14aa348a2e0c5eb10be218c47a8925097e170431c4c5b8c662b646328dfb004e2ef2525cc5f14961c8a1c3c0910c66429c62d8ad9104e1c8c6788c8718a602ec1c98f5d23a6232c1c38b9aa14f292c62fcc5f105231f43198a54a13720bc4138d72a0f318cc4148a5594aa081a4bfca9312fd41ce4eb9022a0bf0904024804520452a4e01d8a92a07f189c705942ea04b47848f9874509d93fbe9488a1e846308c434b8041053524c641a893093430aac4d04315862a4fc2332c18d0fb6199270ac02b1c2a5cea7decdf90f013dae359858a9e9700fc01e88512b09098e13186271b824e241b785949dd31fd4af04d158d6e3452751d3a90ab12b360ea8a5b159939f6903919f059d222e44586d89cd31fbca37860f1cd139e63bf877d09da1a0c23086de99cb1f543ee8ce49ceb3bcc81b819b1fd139a60d78a5a9ccf1b5c0ea4e618dd61abc3ba875c9cbf1a2c1a74e5987d628d2719c0b91f1138662da91009c2f2e2466e8ca918ea102c56549a184b6268434d83dc9c2b1bdc9e849a1862209744d04e0b8fde382a672c36919c9382e30393bc8d271fc43494dff8bd617a469d4df98d0653326fbc6292ab9370e28c84ca8dc7194c3714dad844e21448df45918c4e55743ed8590918b14644624da3818a074c6cec1871cc123163ea88c496d30a7c5b482969b270a6cbb091f29aef08ac14d4d69a10235a47828271217935a613d97529ac7118435795969abb01c4033829e9ab7193c84d4d4d838647fa6a5d41705a1099670293b284c74784a43944904c609949c548818c2e22046ef4d3fa89e47a2697cfeb21b6067481c4d27a02a3cbc0cd905e9a2b532c3ae4d0f8d5e196c4c24cfd85a61a3c1664ce78046031405548c7918e5c8a672d52703a9338637a8a0d03aa1d0c6ed409199c2024438b946f279d169664c8b6d1a16348c67a86150b49055e62a8c7502ae2d3a670c63315b20244525cdfb188516962f785a51495336e18081512d15331624784831e2533062d5832e9353169c4d4409181222c4c658c82f164902460488d81105320a4639c82f105a35c2048c633012231cc63e88290c0e26641024c73812220bc413882d1ae635c455dc3fd0c0e10c4403870d03e22a6e3aa8e108123317c54d8c7d1052478cad98c3f157633fc6328b6d01222ef2414cd1d1052348254dcc4318be2a6c9e78c7318fb348c4118d1c98e748dc1bc8aaf074e1cac54f914495772aec923946f1c221c342a94c5f988620b4413882f0c66081c6b883791ae530fe0728e070fa22852611ccc5198610f46604c1b8c5252525fec5cb27b92f464bd8461270d2f26157954c97830fd49f149e7889a1a444f34bab941a376a5d1c18529152dbe3df8e0693ef1cf4506495b8c1627da47dc95b12351ffe47d87fe8bdb17b42f78b6e97234f941684b7b87fa172c28c8807151a47625b4c6890db12d66155903e969b33fc05c8b6c968701049644a97952e2c7a581c4dd0aed2b8628c8a5a95af070cb084ad38f721e2c2c54ad1893613a471e8a14959f1b74570815116052b3615782d285ab1fc415582d4958f07c42b34ac5a56a165255fc31329152af638693eb1b912aee30783fb13461d546e48a5b1406254a557caaf157a332a4a1c94317950df6281837c955f2af45574a6f926a29ba559c18f030e008a557c399191d2aae1c98cee954b4b7454a4a9f993234843cd8d0a9537140c27e8cfc952f2c9c3cd8b04952b0c241c44841893615da059c7dd0faa02ca33ac67510811536269854d09ad28fea568527147e453a26cc5cb0a36136253dc2ab14f52a4e01e90229523) (ReplayFast.packedGroup 6 0x13f405d86390b82247c49088b9114e23d425f84990c5e17949208903122e147c00c80132e1641ca481c0bb19320fa42078ccb1c1e51c463246419a46049c2f591cf1a2605f420a8cc119e912a6691812701d217ac30a8d130b42433443b8921120503a60938d1314aa253430389550f2a1c5ca3780e916e234340a98e1709ea33da074c6130bd61fb45b68d0b0372054c3208e17294212a407489088f670ffc307874912fa476495487891512195a3bdc41b0f662dd43a4877b0fb21f4c6fc89de85531bd4154870f23b1486eac79742a42b0fd49f351eba9aa2b9a069c009000e034c8394ae582fe05f4572440b88ae15a21b0c40b06c12a960838ae691b3089c3f883f527ce0ab420d83090382549c11a823310e226e4a1c8aa515cd0ece0dc850d2b7a23640a983b2a38b1adc4db51c1819a0e8411391bf10a20ab44eb808d04aa515270cc3d107860d2a4c3c98727cd383e61a93952d2e2fea255cd4d02d90ebe8518609075e07a4089810d123a130ca214361872a0d821d9c52f076612aa645d6e919950ace1cc83931915049e15981270e4618a4a4a8ce199c233fa666d1e31a9118de48b8d3a8567049c62f8e0f024e0acc31b84f5199a107408295eb1c3218ac0fa8e310e9a51aca4d91c523824ea427684a1078648540b7857d13d22abc04c8a7f1fed386660d8a549c1f47ac159c2b3024e317e8f18c7c8567049c66682b318be18cc10381170122306c56c91a3241e5c64923946f01761bdc38285c1272a306490a81f11c31317e1598127104e18cc103809118362b648d1920f0176317a159cccd0c56049c20e81051c6257acabb874d28d6526cb118e0f0b9a12841e1877f056613b4129816f051615f44f48aaf2d9a44fa534c38f14d147ae27e96d8856747ac3a68e0f05661dfc3be86d70e5133366668c42a42b1d1cacd520f98a6209c61a51ff98a6208c62751e7882e49b2666c1270c66409c6668629083e306cad588171d0a1d443ab89c6999b479c8e78617199a209c2f597190c7247c627a8d36999b185c2f58ccd1207240c31c51e798fa473c48f8969024e185c91a91e7104e46ec67851e7923e25a430b9235199646ec093425f84be0bda707c10929092c5e1278b171c1d477e307946f00fe05ba538c0fd020229c24d0c0011341475e0668a8098fb18cc63e9553105e35ca8e7cbd9104e2ef2479c8f316e14736084964a80b301641cd92a68b4f185c2d351c5821258828e0c1090e9a4704b2982f6a38304243a68e78801b00340978a80a37704243a694a91cf1467e3f78627207e49042f2816f12f61184b0548dda5e213d4ba6483f907e237288fc97b0ef9434697880bd2bed432e37b9470a17b0fbc51a45a78b4e2802660c4f5198142e605d80b9168d429e052919b29453f2638994e699cf04c44c242eba20e0bac7e242378f62059411b490f831a36744b945678fde3f242518607037e3ba4230846303e2159a2c2d7330269049e093890f0b0a2b125bdca8319cd20ce2898b7a86fb0df441943578f7e0d5a4c7c5db131d13c603184f0824f12940934fefa5be3fba7e4c1bf2d35336e1f58cda825307040944e3f87ea517a6ffc7f31c7d103e2078dfe9d0b20a4937437586ea47c2540c3fd1501393e04880528e07019c3814e4b8556383a6bfc2891c951b9620b8d7e8ce719cc37242db871a0b6a4c7c5cd131d13c635684f09c2f168497749f3822227ca4b8c2cb12e137fe0bf8e84944b186c51247358d461cd2007c607001d271e1ff89c691d71fbc0e0969b0946189c0c68e31022623aa680c0cd2045161609386331a0216143914d01824e33844874afd81fe2bf2670c82f1a89049e09384fb09ea243c3198827105a34dc69a8d330b0b37ec2c24afd825e41ca565c40508122bf2563c6f507f205bc2a985cb100a1c3c32b8a0d2a052b164168d4694e710142048c70921f33fc093890389ea33d2478c9d7025e0772468c8290c6618d66fd8ad88b570ffc30781bf1dd2243c30787ef0c6a240c09790228ac7189c562416f87f2154c403412782de158c4168c850ac6209c0b78c870ac620bc0b781270c661614641456398ca05be093863302de158c56c8563105a2f5c91b8405105a351c67785eb02f60cbc2d58d348ac720bc413856317b2185c20288270e4617ac5398917197e0e641f0842911a223c4b8c863894e717ac41386171aae29cc31c892110ee23d448295cb1736491ca3787950dee37ac69b49a987320f842144563958e10144d485130c0e10c456586f50e1e158c670865b13d12b2e91b8d4519da17ac0bd832f0b5634ca4d4c633158e48dc2028dff0b0a33b44d48d52958f18cc2c28bd482df05bc68081270c662ef456c8411246e332c0bd8ccd065d05be0938ac702de348c319872318fa409c307894d186a009c8d18acb199b16ac67a4acba8de1c1437b92470f2a17ac30b8639123e24844b488f5120a4a040738cf51bd62b2c6854c379dd207c2565c1f10e8a18d2479d2f1186d05be67f8ac7082217ac66681bf0c1e491ca37868b11e617ac91b84110c2e332c64c817b132240fc19787bf0b2e05bc6ed48f3a46e23ccb608aca999b48dc30b8ccd2d82332c5b68917246a26bc64c4ccd8bd648dc2088acb865e05ec6654ac7824e2ef22b3c4c30acd243e3a289e88c6b06fc3078ee90fde13b44818461158d))) (q (ReplayFast.packedGroup 6 0x7d4a7b950908525acc4644335866a13660fa8bd2866b0cd471583ff14ee0cd43ed8629019e183c0df87ef09b209dca7c85e50a321bca26cc3350fb637dc31483ff14ee033c20d860f037e1fbc26c8a0f0de738f44d844d9837e53e437985e524160ad400484d8866b0ffc53b88db08363074a37924719661c2c38d87a7066a0d044388a2700aa0e0253bc2e51a8114b6251852c8b8723242e196b08b0f0e648de89a885cb35acaeb82e50b0d268e1d38ac70541161e6258bd303ea2e4c55a91e318fd0b96aeb84a51862542461b84070fde18b48f18c4b196633a463f91d307f20b945c980e7037e183ca37924723be01fc3d389a30f761bbc53b88130b0e36da618d5d7083618b4618896d102e193c32889c7172530deaeb81df05ea30da650ca03102d30de2528317183a2e4c54d81bf0c1e491c61b8ca0983b101c6ac8a071c252c5e20b8b1698074c0c1c44ac787fe183ca39905e930723244b48e13246e3562492cce91c1a353a3ecd247296a1bd460194950b9205aa3acc7590e9a260a366c749124a3b9438788048ad71bd421581f10e1e307432b44fd8d9a2b1a0ccc6f50ad606643ec84fc9a03040c0114cfb901a57a267bc38d23a533064b4953e994351bca029246992b592465b4c638e9e268c50a8c5f941a254a156c2ad28cd249e2508926986357a48f18d6b18962ad463f4c1d90e248025d8c72f087a4582058c0b10a652ebe98c854710052de6357888a96eb0fe44fe4ac5955a13ba1c8c23b24510b7e16f88c9080a0e442144aa590e23eda548c7a70cad2a26835922b0f0129b632b91d894d30fe440391d90f5a1e9c33586570efe1ad417b4a598c0205ba518c0bd2bb64bc20e8c5f9017a07448e948a986120d3a375c80723b21a2c39286eb11512896155825105de59c410b480b87fa1c74342880a93e345748c284851e61277e1fe871d1f8d273e15584171461271686a90d909623dba1e8cd4b07a2397a088ce4b14f60442481c97d065e1ecc49042a9a8de1c3caa0860f0dea0ffc0df87f1083615ac1548902924303a4490497d81d233848138dfb065d24865628cfe923f05f447845459c0e15143f248f3871e23c64789354909716e442546398cfe29622f5c17f02fa2ec22b5c6f502de102e327840a89fb1f4c4388657192913ee27a8b5502aa2de227ac15102a63282205c743144d0ece97c854e86fb03a40938cfa865f1c8c074c63301d20cbc84d83b306fa0de4742437d8766049c074832f213620bc6af85a1105e17ac3198e8517aa51bc9239729144a1a2c4b4837d1192317c4b68c8319da0e4c49d850b0296340462743b381d20cbc84d882f0bd6409c1d9840b0b42184c70387bf105e18cc7428b97122e354c28695cb10ea21dc48589210ad618e40b98aa506f9102e2d08613172e32e40c589fb10f20df443681072af6078a1d9c12701d20cbc4178d5e865f0ecc20587b3065e102e1d984fb28de1bdc307894d09ea03a441381270c66359c90785a112fa102c27e88f28817184c41385eb0c72247c490890b114e23d4a4f84bf190e12642e2862f1cee1d3408b8173081613ca4bec0bb11e707d48d144fb876603a441385eb024e2e6c6b386130b4247c427d4615808647da27dc63913f6248465f8877122e572c6ab44f581d213ec27a88271a6d13ee09380e9104e17ac6b38a2517b10ece1d98dfb024e03a441684fb09ea20b469a450b87c6101421444fb8bd635945128bd687672dcc074432f9bf6409a0f1c399139d03a607481e3065e277c1bc8c7c865f03a409389df065e142c41184fb0c2a2db427d85eb138a184c2d08639123e248443b8905183a4bc41d98917185d18562f58615296e5d34479450b865e277c0f180e90bd6049c5b58d111866184c2d080bd25e20fbc43a887b10ee242c45589210c7213f4588810718fa381c8f18ae70f7e318c0b991b91a12432c0b8432f93be078c074812713e213ec5b685eb18fa26643038d051a26184c31c891f124221dc48283b31a150bf640c834e85f721d417d887883c72ef4074897d204e277ca3792470d161bdc1ff860f037e1fc42f581270c2e29a439286ef0dda1bac28584fb1a2616840be8639065e247c4908401082225a448588f5102a0f740f187bf01ce15ac2e284bf015a408c4ff837705fa3192285c7f11a2216840be862d2a46204c2f284010f7e142c7144a6992fa409c4ef85eb024e27c427d946f0e1a491c34583ff037e5aec689817d065e1004208840d18ca332c1558a270eae39a24f8c0e91a39277e0748828938b30c455a8a6c9377245c622497d81d231f2478c1512bc918562d089ba81d303a46fd86148e97089cabf454581ca1cf43a58e07084207043f887890f22255447883dc82d315140b448f1856a528c8f546158c661854102436186020d8230ac0e923c6049c07490270c2a344c2d0861307ee2ef4632817d0e924aa420887bf1c262214421856f08ae13b4b6380ff020623c2320c9d703b9185609380e90c82545c3098c99199618545de4903944e1d0c4f889e90cae283c84b8a91056919065dc8c970c2e545c6638615aa7626422e0c17f02fa2eba17dc90703720bea254d57d14d103a6074812714aa12a4320920f28de1bdc31985c103ea468c27e80bb138a33da2e0d20f1a265aeca3786f7248e183c0df87ef0bd618cc30a81f52346) (q (ReplayFast.packedGroup 6 0x25544a687950c0e24945c9416b82be0e9c1cc801502d60774aeb8bd31332181c00a8099170a080421089991c0e0bec08384d90b12257217dc5af1fee03aea8880ea83bb4ae40b5c1f517a600540fa815f074e05acaeb946f248e1c340f88399153618b43aa81dd1026186c3df899119d10b9638e87ab1b9107760ca8bb319be31e46f382da82d751bc00a815f03ea0334811820f23de2af430783a707320ff438e95d7248e52d43dc816b248e183c00a81f5037e08e43168bb30b5e07749208813209a411c26e855e8473189c38e8a0d0b6a531c2c7846115c107765d985af01d6411a0afc15f03ba005438b83fd17a6106408384d90312060c10b82d105a604d401f8a8283bb057c95c95410029057e67d815f1a31066600a83fd05c9057e0af8d41196631fc5e9840503ea27645c9415f880e35bc659898313510296068871f0c164e4a00ac01504720fe4a9b8c4b1a32057c0cc8409014a54246a081f523a62e4a052c19902be08e41fc80150fde07d49f38d4117264bc405e81dd1c620414a5180a50e0a1df20eec879120e21d411c89171a9e054c2fc81b90fda0fe400a8d590b5e1864286859d29420bec460879509322014317946b25563e620ccc23902be00540cc8d6f07f2039427e87430a89066611c8015033235ba0afcd19047200540ee950902be1bfc674891706691bfe37f8c7f23c635ba37fd4f707c60b642858c371192474c4b48b5f166229dcab484fd1729057e0ee815f0c1e08e400a8c7f021229a20afc0152a121d6416c880d084651bc38286f70472491c3d387ad054a06fc1fc87ef0a16232c453815f015a408c51189ff07ba0ad400891ef0dfe20345d987e30f4641323acc0150f6635ba0eec20103ba08e400a92470f4e31fc084875884871d3412141dd8402005411c924728de1eb43d3865703ba556437f8bd30a1623244b487da83bb183c1fc83a104ae1b5414c829f08ba04cc0ee46ff92f6529c57e89848deb1c5437a953708560efc3a188150d621dda10fc60710061df43d587a50cd503c61e08e2281df0a941f490d114624a0437f821f01e203bc52147d387de43422d5c62715ae20f22b5d2f92c5d0cd65c9833510ea25a4ab48bd2863f1b540e74239989632cc68c831f047215aa254c40f02fe1674254456b99d20e6415c8b92863f312c11c8ac7063e32cca8483a70b550c7e659801504720e9c0fa831f0ad6491ca3787ab0f4a1c140ea86d52d3915ae2b592470f2a35bc68c8bd31a9e33a40ebc1552ad2560c0eb456b87fe1f6218fc01504720e9c18f924728de1eac3d2870503aa1b544d183bb25c21dfa18fc2392a120e9cab685b521b508e66258cb3063e0eb4aac856b181e25045c98239234d15ae18f8ac72ab20eb43e9440b8dea102c2b547d3996616ae4a08c0e894f10544b4887d250258bc07381732952552c58b431f863e473400a431facae16ac253831f1a3113660839098836705440d984d911e10c7e00a8b45081231fc6598c4b1726142c0dc8de523a6232c2fa8d41063e353c0568715277516ae0fa8d1917a631fc00a87d31896142c46489690b561f6eb948d588fa700546a78d31066e55b42da898121d610f46a044a7802a35bc37a82a90816080470387d310e2195c253453d89365b820a2c1090c4e051226cc84b10d10cd62a792f11a710c6e26c88da802b005468c42e58c1e1bca15cc40307c610a415c88ca856721a42dc9694802b35ac62580152bad051624d93690bca14643a9401598c6051400a833505ca47d415942b983720ae2159cb4516fa334c0dc8403072630c41594145802a318c19a8b4505ca0514b2d860b0636476c083862f0fb50c6ea7888b3119621dc29e860b2cba0c6c4a9c0ad020e254a18dc1c902a20c6a4a9c62f27261f6e8f68fef254914f65be81b90565051629e860b002a318c3f78145020e30720a2c421028914f600a94f1066a2d141728b7d19a631b40dc83930566256c285401598c60b946a08015020a38c43178e77093613bc0c492bb2549005663182e51a82182c00a8419020e18bc84c849b09de06240c192a5107a3fbc9c9401598c618c417283351a8207045a287db07f209dc3f7860b038253e42f283f9020e005429e84ef256a425c8f4859302691f6e5c987db080a31fa3edd6570c1610a446588772b96106408390990312060c41e87db1a9d0ae60a8830105710ace5be8ca30566334c0a889a90602254a631c335040130dea788b7d19a60e4c618c42912b7232c43b95cb122e34e24a9c2b91195246e22584d291f70fe450191d900aa485a2dec49b0b7905163178144916759842148825192905160e0849b020e42642f2814525691f6e09491e88b7b2b5c3139369254a3fbc23187da863f21dcb9a81c90b7a0c7a195c32b0e161c6c47d8a0d065b1e9c4a9432b8c165c549f6895b0f5a1d5c48d42bf8c52182c3f7849b183a2b5c081883d272638f43858c6317550ae64598877039a0724195832d0b7a0aec15c82be983b18a430587ef093647b49528ad71b72118c41e8e3d142a283428c8b8b9c821a4a51bca370c5a182c8f68db90eaa280c50a81f12cda37fa53bcb8b16bd26c6385871b10e11f6e41e93928de7201c8ec868b12d90cd662583352bad136631387da866b13641ff8a7711b60cd41f1860f0fde1bcc31487db819e06fc24d854c8de7) (ReplayFast.packedGroup 6 0x256e5f480989187189c461495586da33924a0c1bf1cd11ffe2e687fe921b18b456847a1921a204a1dcc1c1077118e633f87a0835f1fcc0d74035806a18e2492c08b21012486b61910e9237342c21e8cf491f71e6c6a348d18e922302208c4150822319a366d515077e1b32460c7150ef9202605e8af48f9f46747f792b48eaf0f146ff8a1508921c6c29e464da40a193233dd2111af10d0e0e1851706c90b5e37b802b09950ac6307946f0e0a05ba12fc537099505aeb7786de8203151c46040fd86860b5a067c0cf062e080c07e890301d103f63198d8115b2290474240cf819e240c0679557062e080c3198a4115b1033e0678921019e0c5c10183f9065e03f4184841f02d61f3c8ef897c81fb033c1978127062e080c4be91df25fe486a067c6331d0a0c5c10183f91012182c385816f056203f433d80cf18fa41cc3ab810104bd19ee33d9026893f0fbcafb9734856318cc33d820481fb0ac407e849f018602aa460d2750a920d32459c47522f9212e01f8eca83db07040f6422d845a58d44284845833a3aaa377d2b7049918c615583f514bd17b6302849b020603fc41e891b004517a65308ec686cb1fc4316936084ef1d24276420384ee009c4228631040618cc10085e91206555c2d0863306ca052c49d882d0c662b642868aaa840717b410189028bdb17a420889032aae342c6e987bf0bd90d961fb83648bdb18cc9548ad88bd317a44814277905231f4318863304020fe40138631037e183c2c0924728de1eb43d385ed083609dc95586ef2046289c1a088fa8bdb157448b81950bd903a60748ce08bdb15740be86332d7a16bc81c458197aa20bc5de42df93f21dfa0f3c7110f01009e01380e903ce009c69e41e7804e049a0c8c74925522a6c3be87d10ef1009e0c8802703ce20b4aab8d6483cf344c0c8c84b004e21142c095570c662b6491b819103ce20b45a48cef213e1d2495495151536039c3df87d10796179c16f954d0eee305c36b8a0c83cf18ccaab8ad90822185c2f68b6d186a427c3a492a92a2a2a6c07387d10796179c0f3954d0eee220c50688770d0e54c4b9a419187ea393ca1880d11f920642314c60d215a033c69f4581aaae18cc56c86290fe218340df909f0e924aa42c093869103027c011484b804e18c42f4d557057d140e1e583bf2862393a15fcbbd105a2f5a101c63310960802013c8450c62009c6af8091905e344a013c027024e18cc74282bf18f9009e31982030a0602446278bd518fa18cc742860f28de17a40138cb08bd318cc742946f0c1e02446278c7d1622009e0138ce10e162a6c0b745038c663a1448b8c7d105e2ef428182bf024d140e68585e91626140cb608880911f034416845bd8c4e1fbc3058c1d0b7921963139488908b211462a484b925e0812422c84514963192422c9032aae2056632882d1909204605c80b7183d18c633d863119311f166c0832e8e6310cc9bc90b68d6f0a6474396aa8cf719ec39881f50c6625f46fd86b71d091cc633d8dfb20f11c7e3ed93868deb1f14584467b8e3e2952318c7310c6220b433d80e9194d18c640887310c6220bc65c86679c0e182c70e86f50e2a1e243dc8dbf0f0118c640887310cce20bc4168cbb0c62041cb0c48118e62209c65f47fd873a10a23edc745093637fc4bd85e70fb31124af34759844e156a398c7310eb20fe418c867a8f4720ac5cb47599bf631ca399c18302b91cc65b9871f98fa0fe4a9b867a8dff20b465e46b787f20c6233dc97d06f20cba333c8d1279e0de42eccc7d070726041974305905a2e62181c0d10e3235f42ad40ef8c3a1fb420882a507d24bc443a896910fa22fcb1782ff060a0c0c0b983830f7e2044399873101dd15162fd8de489fb179c27e450d88365454742431b8c1a0c6a27ec4d524321124432427384e63b5c855827920ed0d8e0448ece85f70c3417d4335801a2b6218ac07109d903de1e080f684e70c54139827f1dd50c5686982711e850c361868cc513e10c3623e848909163c5a17ecf3120e211dc79042fba2223cba153c04b08a1096603b81928473066c80c4015a33a3a8a006c015014a00320f5c67b111d066609e926a81a75afc0f58fd103463aaa006c199002a0034ad980d30e2e1df40eed3c10f01034e0cc955903ba0eacaf4800d122e0054ad980d3187e16bc07590da83bb003400a95b301a607041fe83090832549c4ee95e883330054006822701a607041fe95b303ba1c5c4aa95512a8e38843d39527033207520eec00d002a034caf489172b66089c0fa83fd03ba10844cc80e509b225b461f87fd142a065c18682fc83331b5409997610efd034e069820083230f2c15788e281a7034c0c883ab06c60054307894d2bd200540c89247001a51bc30783450e1a245cad98199054e40c41e588e303290776ad9822707fa47644028de31c4217242e887a72a4e47e440b81598d6e0752069c015001a06441008227019a408c069946f248e0564153870d1446154c541808d04b251520ccc173002a064411c8bb283230644100800d002a57a438b80cd20464704422924683230664100416b8ba21764650894682bf17e4ae04105800e059a006c01502be05ac8eb820115020644022800d05560ff40e08667020a10745ac874105e60c5451289df14f905ae0af95e928ba00520afcd191966057c00a816b2a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42608481fc86570cacb3a881510921faa27ac4f517062d944108b809093392c1fd82ab022e2cec0fe482fa00220b680b846d201920a65cc882790422e6a40fc0991b3a16c23fac7132d050cae725809f103e06fc1fd88270fea3f1c1954827acf616aa40fce4b025e207a411d1e30b551e8e3d18b98903f392c08b81fc903b027c0969664902b1d34b3a47f58dee1c4c015832a8fd70aacb4091c28faf20dc02589d08f8b222430e95fe8f671a0c9ce4757889e4fd40208e9e8e471fcc3fa81d48e171c2c59a80bb16711c2e05b80b917b51bfe20f94068deb01b423346f3a40e391c9f243a589be15da19ac02706690c3614a83a485f70bec18686f313e212048b346f3891a5bfa366c0271a3119ae77690d902463dba319c1211f8118be77690d50902436230bcd9f0a15184e0138d30862b478418a91f28c170fec54180c50599181e0138c0e8c0b250c5eb45ef804e31fa2ecc02717a5167e013859e8b7b0cbc3a681151f4252122d5c5ab0b7a20ac4108d728b7b347440e8d228b5735c46ba88251a41169e31085e48b43048476742c181761bf4160459f929a55d22ccc0271965042e013810a8b0320846ab453d8dea2ca229ac0272535140e0138b22893f10148d5940e8863009caba43978f16147a1c6c1f124010e0e24d9312865f0fec0df832e86570aac20b8a0f0cd60caa197cddd0e9a0cae1558417141e472c12e89a10ef20b3a18dc8a326f9024604885bc840718b41a182030bda1d5c8f64203868617b451b40278406009c63e42bf873221220ffc6b50709009e18d82030706080c19782bf004e18cca9781fe857f0afc10187c50637080c52a41e7871a079a15fc203057e321c4138c64857f080c3198ad90706080c90782bf063617bca57887512d2377c197863315b2009ca9b8e1d0c160cac1e28827177a18bc1bec86713150cae3198ad92a6e0f143058e1d004e219c4c5862f17b10c6e5b6882717350c16b8f93b2857f080c19782bf004e18cc4c08206860725ec9b442bf8406009c40f42b990f221b429a422b80d2064a101c22b0c663a141018379004e081a115cdfb0407009c621420187c20e5c21441e787c2589a0c5c7ed0fd635d2093c6d703cd03a627085e4819f04c40174027819e18cc013860515b203a44138d67012203a44138027019e049c6b340e9804e18cc3028ad9019e344c2cf80918c161fbca8c849b10ca16aa013c0cf0c66062c7428091105e357c0748201004e32e2100c091031620bc3198e8501d2360462780cf1abe48dc676838d04020ae45cb42018316024441780cf1abe48dc676838d060218cc74280e91b02313c1f181f507fe491c2c088db0f2a185cb469234804f0cac01340918122033c1008c988123033c0c58091246e080c11585810c2e332c5b689af246908ae319818b1d0a03a43058317019e024470387d7045610c440193eb042614f2115c71b0e162832101c0e90c66062c74280cf01221fc418d40e9831603a2048c0911a21062e067818b105a080c11586cd040232ba115c6ff093e3592101c20311a2240a101c18b07c20c5c41680cf1aca306c91b881519de10141c6820304563144152850b11920c0c15f89b519810c0e0c580cf105a359418b923719de0e34101822b18a207d415c830484572f2428183030ab608ac4714203831620b406781271ac9062e067818b0b321b34101418b819e062c468837c8317033c689923719961684182818b10ea25a453587b28b43167c0678d13246e332c3f881bf03ea0afc2d389391a15167e067837c8b331bfc689849f9836009a18dc3ff0635080e64b8201a3c6009a067c633019e18148f180cf0bb2184c10082030b3220bc4118b6d0bde167c1978c671936182c6c085a113f627bc8ff8771177e0a944a9849e8b3f17641008599105e2db42f78203019e184c0748c650b423264379860b1b0227ec4f78ccb186a1dc42c082a5093e381c05689b12725166606785d90b322e5c2f7820319062a7465c4599819e3472298c5172995080641480cf819e27fc29882010e2a288c70e42018a6227fc100897d0bb2209c5cd87230c2616642cf8d368b33181c4a6920f104e237469b453192fa17641008827173632fc4ff855d1aae1664298497d93fe08042ec86130b422db44be8a2519e925f664c85d916da27fc68585a10a6314c43ca8e1d12f9289e4798c5a944b181c4a6920f11ba1c8c38a880314471e943d5911e91bb17bc46e49a39346348a4ffc20114a9277e3a6824302125c9a479c15102aa2d9a37fc6ff1931199e2f3877c840308042ec9028840317643d9863312fa199c10047b39bf60afa379c17f11e517663d986330c0a176410187b313be491c1ff860f0aba18cc1bc86f30b0203a40ca8aaf074e16840be88db2446411a3d9c9df13020cbc3d989de8e871d0c3bf49df8c662b640fa82bf0bb2157431982030b6653840be850d032a2abc1d390468bb3478c31985d915b11d46ad5875111c5277620b948493b30304680473184da1cc24e7c607175d0c161828b6c93471574645494187f625023ffc5d50ffd0ee631783b88ccf555c33340ebad7a03aa186c5970619260e3298c5e921f1064487495dad9a55b2302cc7d2bd10d0e30283428823101c2084631819218c2432c10310c90ab60e189ce84070c5c1014027862e009a060c0c10559) (ReplayFast.packedGroup 6 0xccc27681e90c7a18ac27485db11861e4407285ad0b2e07dc0fc80fd05724f9c1bbc7e10d620af63bf85aa85731e442768117022603941628a8f0aba026415c82bd1b522abc3f086e3001659bc358844d0126382400e8ebb14fe3fcc7a88ff924be3fc215cc0990f220394315919b058a2a3c2ae8353121e1f741bb81d50b560ae4582845329be3242229c09908a6016436b877e88a71cac27a914529be2a7a15cc72b0132116427882b9010a13d47828ff5228a025c020803f06521b5c28442b9813229fc7f98fdf08a62ddc15c8d3489eb13e404284f51fe63ab423480411fe113c63958099159e2a5c7fe4459873233d40d6ccff035a2c4a199c4ed03d253ea198cb1b1a522ddc67a8ab91a6506b65b689c91a15050e891913108de3c1207ec1c107ba050c18594ef27ce0b144fe8601151e18ac2ae81f906660adca2584ed09d2466c086811303d224742ed8f57004a230c5af89172b662964aee8a8701fa0cc44f386990a2611640d78a3b0cca06b427885668ccb13e42808d448acf40040ce905089e311b423f882d033a416222cc4f108b244e484891311fe644843b5847f0ce5116622c91232256423c33a90ba88b311b422c88e111ca480c49b891916324b1a278d141209244d489390bf212611a427882488a2709b45164333858a07dc54781f901c207041ee830b29de4f9c4fe86010c5613b4274919b16be245c8ec81e9123a176c3d680fd06620ccc83588c3009e57745438299012d06be58983931611050e162860103820f74315814309d2201c8ec81af0f75130e0708099155e0e9c7f18f6f159e42e427d4387900e47640d78a8c828718ac16281430c0252d440341438b5a28f40a1943686430fec19042c5858a07043328e0b0946318c2b388eb07fe1fbc3048ee90a260e1c08d8bb10c5610c4923894d13d21e943d58745130a044c08b90a703de130c1ee90232e164ffa332c3870c6a10c2162c38718b60b12306c5b512ba45222c8c7f10bb6128450688c2858b318c56c860f070e10c449e811b176218ac0e085b512ba184c923946f010a52d49f5870f138e40fc1629337031a25fc1d38f068a27318c0e0860d0b22126c2898e0b06ca2b622c8cc63176216441d3860d127a0e1c31581c10b6a257472983830a32199444b84308ccb126c2188ad917a2319a2c8c49b18c60e1c718818d0cca16d42c8843115b21c54633c3372dc1199663188eb0cca2b625e8c71117a2179a631d561070f140c6308e85070e2b62630c00d0a052ec65d88c5f801a25425d8ce851bf60cd44a84b0b962633fc5a6891b09f23e2257ccb0b161a2c5457c8b0f09ee2ec262dcdfb08610f461fa82d107a20b3226dc3a109b5315e3af8b588c8b51943224c4d8d9a07ec5b64c4b81320eb47fc4c439aca25846aa4c3f904a306213fc82b1a8d09e61ce8d1c84e309e48628271214109e613f827920dd30de37884d6986330742398f3a983f420486396a51dc1307617e88b3091211c479248b3891a122c4594c1b8fe216aa314d51f0c510bf617e9071091e11e48ba4c11904a2e6a5d9cb3b1a652e1e5d98bfa89e313c444648a987ea22a251fc34f06120eaa0ccc5490331157e2af913c8a4f1e5c962401d970e28fc293801c981f118c2d84bf78b62025423194a7214a4ad468a856297e3564c99c4beb9d5e3acc23f8eb697d30e741ca8cca97a744a48a184b11f052f262bb96ce978b17ac0bd8bc4976b0ca465c4bb3873a0e4c5fa4baf87560d1a5cad1471f0a12c48974b938d222aa25c2d3e52c6e2e125c8cbd510562f5a5c3ca3f170e12042348f24970f3c5c23a9152871b0e340ea4b85a89e113c8d88f6c86ab0f941aa4b8382362c945ac8b25170307ec5cb4b7d997205545c341b3836616dc4784b738a26146c0b64b5f8c0237625acc00d1d092d164158d349677209469b4b39a0d62e422e1c825190d16762ce8b388573054415c91b483cb187420a95a503c90b6e0bd81e70b860b6a59cc39902aa24ea59ac12b234a0722598c4ff2d4d2c8e24d862123523fbc27740af8bfe02bc96a45e98bfe3ed20d6d0612282067480b41ab964617a40d681ab1d512c8e75f904703523f4a58bcbd517ae1be45e34b1182fa05fc5da485590aa375a57ecdf5005237ca57ac0030d362ba61eb83c500561bdc9a74abd87aa00041a349518216140a1a1c3430bda427a49ec6cd157a0e642cc810b0a0600342868334926b1a1c346878092075b24960488f87965452122c903048a298239ac4e70efd192e1e095948c8b034426a93e5111d190e40786a30c861f243258645127a1cd2321c6a312a223fc49f89350e6a190c3654027810a0fbc735400d804e0032551c02715452b860138bb295a3009cb304abd804e542254ec02729ed2a0e01394f09503009c6b64a79804e350253bc02714f120c6013883094d7009c62b4a69804e334a530c0271991297e0138ce894ab009c6754a4b804e34e251bc0271a0d28c60138d4e944b009c6a84a23804e35624ffc02715d127ee0138cb493e3009c65b49b5804e312a4d7c02717d526860138bf092fb009c5fb4953804e2e4a4a1c0271821141e01385069207009c63048e3804e35aa46ec0271a35236e0138d4291a7009c64048d1804e313245dc4ed00ce234a433c39302f6101c07688ba9093326465e882b19711fae71b827f1b05)) (q (ReplayFast.packedGroup 6 0x2ecc1b4944b187607e458d80b708120ddc1aa8c9e8037184c4068bb306d2512c61d8825003621d412e821f1a524bc40f0421f86ee260438a821f193d09765d983691636049422989810e2a087e5bb821f2ba234aa00dc9690c3a006c91a8cce8037184c4068bb312d24a04073861d06d2512c61d8601094e300412e87470e8205bc64f941b0035097617b877f04ba36fc36f4125824a2c6a229cd33024a327c1bbd55706ed0fb656e90b916a90e6e4088af2872b4024407900a86b32fac1ac9001091a40121acc4870902405a1a4c39b072a3222161c35921b2435c86a8469199d0aa641782a9202211a480242a988e611fc7ff42a3896e12cc80041e183f62dda0efd46f1f561f72092cd2903c22ddc09281df1a66478c22941df83c22ddc69481df199e54d443a8969024a184c71d95691a6d07860f081df9a52077c0928c6b16ee0a8c154951706d10aa630982a9289651bc69b8c3b0dee53b41f180bb1106229ca3842a38c2634cc5d98c591689077e0ef91e31a6d077e0ef811b03fa20345d9861306ee512c61d8d2901760f8c3f7861d080e046c1ff946f248e1bdc387834905460b0c45288a7094e232c3fe8c00869306fc20b8613141e479ca068c9f12c20e64268805283c307846358613069234cc5d98b45083e32721a4c1e118d628ec6678613080e38ec69b83772ad2512c4b4964f18750786667817b1476184c20380ed03c225a446488671eba2ecc1bb944b1875049620383e50bf202e4a9a887510ee25a44658c6b01da10a4b44812484034f941a4413ba46e219c667409d88a25d8c227408191c610c462b850280fb01f43028aa30a8a07dc5c4407d953e1ffc551807d1aaa0fb4522882d18ea38ec2c0407d953e1ffc1cc840707c206ec551879b0f321e740aa8ac9112e321471d818b1aea18741008cef060255a4500817b2c02264444188850a46149409d807d01021f0c41c88b1013a1ba452142018ffe1e6c5518a9f112e321471d8d750b3a35940aa8399080e046c100928101ce21243a68801295223ec04b89cb1a6908064b488c91eba08046288815182d225e20380ed13520b6c4648cef12d24a04a8b8d7490931ffc3cd8a9f0b3a359410783990236039c3a68801295223ec41b933f1a6a0eb44f080851e0120b64108d5705b648dc66e45459aaa0fb452287ff153e17ec9aa8877119620846ab923703ce33721f6cd5507da20b224fc5811aa90fb655187ff1aaa0fb471d8c750a8a1edc0fb849e8a8b2a8c71d8c750ffe355454f84050a89127e54f86050732127a416c581153d1ffe4248cbd15461ffc0fb81fb153e1814582882d29ad1ffe5ad8cbd19522a8c3108849153e535c3ff9517155e2a2a416d1e32a2e31544338c8e8fff10242028cbf292a31522d3ccb91ae21e6c6a94535a10e1fe4845410b8b4e2a04006810b13fe081c00683792345042e54087ff0d9a00340858205001a0de429a8a5e8fff1f74540410b8216166229ac2c500a614d448a47dd801a081a3d5c05d1132041a3b2d1d119b5169e2d3939a8eaf0a5437042fd85fa30744598c311e451bee6b9942d19d91b8e1509459052d13ce2798c168bd72f142f58cd08db7194c4d346758e462c1a339c5990736181a2d3c00d150114b6889876522291426300800c89e7302c3cd8bec88b317fc24d85a6885f10bc22c8be1180d116637d86f917b510be6a28bdd0e023052199c417287d086620b8c0283df0b140294185a4565bc2086c7ef1835041e3539380804f009c27640fd964a0ccc589402783de0b14547855d01fa0f04013842f021a247410c81850a365c8c2d6810703ee4c3407293e101320fe43398b0b06ed10be013862b0a5a13ca10cc10d174624720d6cd2f04323f440d28fe2804f0b140fb81f90a1203f41e183c1151e07042ae84ed03d203942178459004e19cc1fc83230132038433d8f5b1f223d5453f80851d3e1d5c7c4819d1efe0d442368f9a804f009c0d68376804f0f0c1e083f90646026407080271eaa13d651388f316a1009e85c802716c5116658983c3078219cc1fc832301322b3c070867b1ea910be27680fd03820b14072811703ee07e42848a8f0aba116427a8b1b085e2c4a339c42f06ed13d61e183c107f20c8c58d81ad0cf62b8c5828acb06a9116627680fd03820b14072811703ee07e428483c307822a3c27a83f9064619cc27c8674804f30b46498cf916ca11640134675835a19ec6528b7f14e60d52339c67b1a6e2ddc64f8cf518ba0d5227ac0e506ee13b40f480fd078e5b1c0e0862b09d2176c46182c5151e14240fb919b01ca13d43ee87d503aa19943bf86830ef913d637184f507ea1ca43be85aa89eb02641d38aaf09ea0dda2b3c15102aa2e22284c2c50c5616b436d943689e3154402591ac89b332e40a88b7c88a72cec67a43d9889a41ac6d543318bfa4ef207ec6db01fa0f641628a8f0c56070426c909903ee0394b6384e90bb6230c19886b10ffe25842ae8377035a10be21788270b02208459489c91a9110be6218b271a8e27245cc437799ea0da669a88211a6d0cc63bf862b058a258473b90a701ca2a3c198842f0b550cc6073833106d2199421a4369964a2be4199c825165103f6b8180fc85731b5473340fd81fa07041ee82c50c560ccc31e84ed09d203940f485db11861e4415c836906ed0ae60e083dd058a) (q (ReplayFast.packedGroup 6 0x3040fd944b02de1e9c2308a9b130a1d4c50184650b2a0234113817310322acc6d08347071606d4434886b12d223d4482859c8dd301b426e86e900451d1e3b98fec886b0aa427d84d909ee10d23a0c13113b20c2cb9d86050a121fbc3a0801d26ce146c28b801b0b620bea3a0c7410e8e04c430287b90d66006c174972f09021dac87847dd801a1884284863e8fa72efc68b8c9b1a06104436447c3982231323dcc30b1bf20034a2586d88f5f32643c5c825197d1d1e09889d906165cec302800d0c4214241fe87ef09ce138400e85e51bf21abc28e8acc8e83003409889d906165cec302862103f6512c28483fd0fde18fc40385970f161d044b083a500361d1c1a08e6d0f3b354c0a98b968e830e2c052800d289635140fc8b830bf21e744788cb90f5e354c0a995e50e811e76006944b0f3a05f46af479d801a512c5ea478b801a0294a258d4502620c2c302878b13891e665dd817d1a211e2e28483fd23b21c74006944b0e9632e413c82270dc509e613c8c12834b06740d281a11d691d6e65c874b873234723a0cd4517061ed468e460989664afa2d2cff508fe3fc2232d2c517ed0c2e28483fd23b20c2c38e870d001a18840fd850907fa18fc403812f0a96026440c816f0f4e18244c2846114061692185c2cb0e1a181400686210a120ff431f8133025e119418585ad122e27a43a086af16a51d0600d801d12d60a6c1d680590c5d0c2e00683fd0a12201c310863f0e821c741fe94b50b620c2c32d8d9d130a5d845d74741801a0ff428488070c4218fc38e944b14b61e2c3c681490b621904309c57d00391196284800d025e04cc1fe88070e3a1c34a2582170e8211940f8874a88cb119430984ec8e97142400686210b6218fa3a3c01b0b62207c1d283a7155e050a3a0c4630c820072384c5170ab10d6600d835912c639b2374c98509da4acc55f46419a1e5392315c6af09d9184e357801c8c1318fc403854b0b61181600680a507fa179a0e5c5f91312072a2f3d2c9172611422e9c007001607e40c945a58ac6165428d89d88b3b15bc6768bd52ad235ca2b7c56f1a92209467f456f89ee37ac6ab88251a1515b6284860112a10c66a3783188a8b1a349294525935a4e72291c6091355142e3ed91ec894f05440a98c2080af1cac02b84f31ff9114e2b394de87c71c441f185e6888b3c0c821819b1fe50f8e391969e87bf370c2f343b9a6aa0544a0c43b7946a355a1dacb271652208458942fd97d22e1a0a1c14329563c0423a912085d33bc477984691ddd07b67a680470c5d0226044801a83130bf400d418389964b220a3c935267505065e98f7b095e3dfa050c7f7021610640508013000e06244b9401d803a006a050c18309361c541ff95f90c1e07044a887ef014218ac56b9241018e56fc3dc40a192a20ffcafc93eb296a1fdc0858379268a0ffcafc84190c1e07043f781ed076a07cc2f292410a3e05040a3902329fa0f741c482e901410ed62e983b5018e074c91343b58e2a54a20c1c7150fee042c1da81890306031c9dd43b58fee042c20c90991bc21fbc1dc437d887a006a1bbc56f0b7e15b21b1c01b012e0d8a101c3f70c81003e24d92db0406003c1bb43558a6e2ff218cd1db013109762d28b5e845b126c310875b26d62a3c27781151c890786a3792470d16327420d86010c461c9403f92ff0f42204c2b9958e83a30f8c05d850b119e22ac865946e83231c2439e877c8277474c1db87d2824b512c38a931d1c3a1804310837c8037049469b801b19e9049667a81250842184c703813b163607442ff81911a662d1418c8d8106f22dd41ef8c3b16ee327c05b835502a20e641da84030392333c43c89b1116a39ec40141d182762c6c09284210c2634a40e88d350c0226641bc8b7518765b945bb8c9f2a6a21ec43b88ab119626a41db840514c631ac71d8d3283a306444158d32832337ec092413b83a204965e1813b19ea04940f08d35032230ec09d8d290e022f0c3098125105634cc71d81fb18d642d45bb4191888a2ddc1168d3304ba33d40f08d351786101c3a495172a2a4aa498a81910efe333ca7583c9077e1c2469691b30d621b7c0ec81d50c365d2464f87890e95097609d825d1785111609d8bc30c2607ec12e422d82762f0c116825d824a33d2116ccf5168a07865e18407027634a430981e1187607ec10a8b770bf228ec6f28a8b193e245c69541e19786101c09d8d290c26078469981fb16ee474ca8b8a3a83c3184c0f0813b1a522ad412e413b99ea126c30991e325b631ac1168b1b06d234cc5a283771786184c09d85b086ef375431187f10a86491c0fe4369a5b6478c2ff86230fe20da2116c61325b608b42d8834304062d1469943698e921114b0491e9128e274a12ed1e318d508b667a86130bfe187c00d81f912c218fc69b8bc31a5607ec2cb923716ee333c51d821f87ca387a0e8c1f90c25006e309801b16ee07440fb8bc283a3184c4068bb306d2006c5bb898103f6049200dc1d1003631aa0e8c613101a2ecc1b4944b1876180420487ed054a4d1c10f8c9f03a234a4a8c85c70e2a273c7da421f8c262ecc1b4944b187618041bb83f91a5226748ec401b8c2620345d98369289630ec3f7840900362f0c0e081f716ee087c69491d30bf20e2c6f28a3b073a327c600830907f2479c1278fbf045a261a10fc613101a) (ReplayFast.packedGroup 6 0x238c3118d1d06a63d9c1d5950518250f466b883e7072610346d94227844e35c42fd88e30c461fc4ae596fb236a354c056814b2e760f44282849b0a864b6a27bd1e3086910f668e8435087a238c43381fb164910f68f18c82886b16ac042cd1d09ee10d46b9852d189e029459283f9010a10f2296d56912d223241c9840d1eb910d627b83f91a3a0e4c471840d086a245c5928d5315162e0227bcd1d197213dc6b98509a3c60b6c64144f7997234742068a072ad110f63f488e2886b10d447140858726238c0bd8597003602140f28d73086b37444338c8288474764872880287db062400e85ad08990e6e037949c872b1a245534373a46616aa1a8c08500350b1ea7983a6856307e45ac41a58ec20ac429641a3834a068a158c7610ed21dbc88d422f85961c920d5d0d90c663bb2026c001009a49fc37941a5834a06aa0f6c63d0749075e39a801c837b0e9423340df87360fb2054c6af0c0236fc31d86d90eea200c2158539299500c63008dbf0fde07ec0fb946f248e1bdc3ca822f11d202a435992b112fe006c2d880df0db24b042bd85770e2e3d641588ac7006202b40e996332e16028c1d28023037a021475581d703da0a2c16384f91de50b1e17b82c71db23bec77f82dd101e31c20ebc19d1d7906f600d82e9037a075c57f8b0d162a2c3c21e81550729075e57d861715ed06f6a548b1316122c1458f8b2903ae2baa018c5b100360e947a682e9006206f41b9862e837b0ba417b8b1315f62c1459481bd15ed00c67a682e900364ac4317828b163e2c7421e907d1ee200c410590f11f8640cc85782dd00090ba6589824787322c120a1cbfb1832209460940a9845e23a40fd801b0152025c27b82e8815351bc06f81fb117602a206fc77516f102a631d81fb07fe07dc11788e9003602a40a185b10c02466c39b959709da176c251859500de029c5608aaf2be647bc95790731c7e037a054c26d045e491c2d8855d003623a4a3781f707fe07ec31d86010fde0d441458423268610d43af87050daa154c15c89c7074e14643c6924106a616541b583dd01520ad416c824709ef5cbc240847521cd091e12385091e723b8479a86a309ed091e76f8f291e5a1a9c123880f113a24fc323450988d23b7478d86a709ef091c232c065168110d603f888a88470a2c148826d003623a492382b72896222ca5a86af0742267c708842301fa0b6404286651e263b8479090812eca4b32117d24728de0ffc0fd86011b7e18ec3f7854b0a8616b448b85470f4a5d2c376805300361eec51986b30d621abc276881307fa0ae439290a326821b8c07e83a7010a1994b3a8f391e4224a411743fd803601641d6809702850f66047808d00450e5e00c816686ff002c009809486832e0c6a28cb90eb617e4a0c973e83531dac87041a383562f340cf81a31d59032669380c9033e06a476242fb8d821ad400e42e38286006a154cf0b2096066c7fd423383f20032064d0151fae068c75940c185f6006a052c509018203241548233011e003411482d105c60ff438e80a503f6512c1ec86e3264e013a171c0c1019208cc114808f001a188428483fd05c6013c4038509001a152c31f42e3801a188428482a90a8e18fa154c3fd0a12201a119c2e305520164060800707fa1194a6c82a907160034064944b04660b3432582fd17e24eaa171c0c101920b8c09a82a9014a001c001850900b208cc27b42e385520e2c0608f4b00b10aa61fe80c108ca029400680c9000e000c31081fb2896142431f91d9100e165c37b870d0e3a1e541a0807b007e00f4020813100360b341e589970f9e0b8c1d683ab0eae245c0b785b112aa11842ca82a902e606d443588f5120a15bc3ce42e3801a0ff406080c9068200fc16683cb132e192c2848131008200f4403879523b21c74310863f08ca02940fc800703f6512c7a5839712c21b843cb80cf02be294c1718d4519722e0c1bf8bf30bf21d921cbc01b0f2a0e5c9cf8dc1275610d40af843319722fe459e8c091c1a2fca21ac64112c50e5e2768e6108690d061fe8509100e0034310863f018203240038003001602943f7813506820e5c00d81430a8e0f621cbd367074a14e41cb43418182032428483fd100e02941d6833f0682245c1ec804e8b4b2ef44128bd88b3b273468944f787fa1fbc27b891707b113de00d80070016013c00e82fb02ca4d9c1d296ce88cb032431891c30556591446a430b89ee006a0afd0dd0ee64362060c30b0e8204d4006944b0a120ff40608df9100e1904a72909d0c55030600686210a1218fc00d800d0c0a07eca25850907fa4764403870d0e3a11942d6891713d214e42a587a50182287c3aa82a902be05443d78cb882bf1f0c5c140c1801a0c2c3a08597014a04d43028621018207eca2584ed00da4e7c011881302be05cc17f87c3001a512c052830b0e820bfc2768457026a01ec3d78151036221a4435890b10ee4d542db85b90bf215a469e42ff9a8a2e0c65c85f90e9623c20afc149244e0bfc3258aaf074e086c2ce8d451706057c65c459d8b3a1ebc3e181510b4916768a0876b2299119628483fd001a0c2c3a091d90e3a006c09a973b0c0a030405281fb28961fbc2d894a508ca0264374809908691196185973b0a121fbc3a0800d0b6252942ed83fd100e1e548ec871d0e1a1bdc2cb801b014a04d403d81f90c42)))) (q (q (ReplayFast.packedGroup 6 0x482452b96f30d2206241d0873711d64754a2248eb9da209cc83a82270ff2310a296c52d19fd23964b3882716d9230eb12925d0dbe0efc1469216917714d4875910109023bd245ad237116922de91b8603116b15b456c48b38296136a458c41b2a2a0202455c5a306a206d2452d141113b448c23691308c235bd498e4109822e0422210c6230fe217fc0e0849b0bca0394703857309ce1e3c31185ff0226243421085b1266204a41aa8611003912ae1558417236e12aa44bc02b0ee238b2433c4e726ca2b9a424cdfb010120e61df9332900b26a421483e713f5015e04c80568f9b0e94556476f96ce0df45b2438f926a5c6a1a4c34917de0e3c5f347378e6e2fea3abcf991d3e123c7cd46e79f123e6c2418f988d473c7c2348f2c8d4345948bd846f1e711a7679584691e6d198e548859c8c9b2a9439e86548b6730d4a258d1c8b2718842c992bb262d164e31092a525da498a29ac53509160f4477745359de6121487444e583a649aa232c2991d9a00dc841848b21010d5e0fa81f712a10a6601b9083053241fc238908085bb1ab42324299a10200dc8418a131bfa0f44244907d12ee4212090c6b10f124b44a9287e4820f28c41be8a78806f00dc84281071d9a12348404107820e41ec01b9085142637f4840847f08e641f483f92cf008235fc9cf806d21160254834908d0f0a09b40908467005e164c32784e513a61142090c037210a1a842ae857d204201841af892a820f00dc8428dfd0716420423f847320fa41fc9678041273e01b48458095211a1e1413682990d3a25ac36092850aba041c810868d06b6421c3e6876f11fe29ba01bc03720fe048476682dd210211a483e85a9008216b4499802e85bb00dc83f82dd20fa11a484042dd82423b342d98a131bfa2a82090d081006e11d483f4037a1024ac4810886725624084359909d273e1574846803729ca1b843ab908b04da0a343c2906906ae1aac4958060806f42045098dfd12ee41f40368037095e12c48438f5f0eea4ecc0968120806f427401b8a131bfa0b7431e8b0285bb37f401b8a13213a15c422c939f211a198c844880f1a910486844939f211a427495890211f5a39e414a828d20d20bdc1ab838526b500de35992b1142637f48408805006e3eb4326909d12ee01b42b8907d05ba1a8c29a93a902424b0436f9359211615643418fdb210e14ac2578a4a8d470b7484088e3061629e216ec64d213a284c6fe82dc8c9b42049588867204100de84092b12042219c5568dfd142600dc16ec9390b6900de5098dfd12ee41f4402908d09ce4224351807321021acc16e92c10dbe4d64845866d0d063f6c3c290870a5600dc37384af14ee193216eca131bfa25dc83e8805211a42049589021052a0a3483d8357070a06745348fdb0962371c7af4121a112423481080e726d2048414a828d06ae0e1483482f705ba29aa090c0e721023b34240812120fa140c9c18047026914d629a88058af616ca29ac77521024ac435988391092225c96085351502042c07b8804912f4ac4810829510cf3b34240819b20fa4d5c7ed4849a11a4084834835f070a297a41cc4e7142637f403c896b2a9e1d3439f84dd204a484c15c88c50a8616d2417c96b052d20b60278022902b41843b8906690233d0c8c6847523051586815903d05ba3ea22afca850abe44cc2b2914a8abf15842af48018112025c40088111e2612cc78c4811896212dc79948018112025c4008e9f095e3a6a400c09701123a823fec44f00391fa630e89be8f9f49d436987c7116d1686840802f0b423eba3e1c09709f23a7a3decb1d15ee1c0459347b995d613e45e347b387a23c1a3d7c227011228d23d3c6b92e411e366e0941f296600723b4c1890a8e00721f8c3f307e22d1a3b2c5d909a2288a0acc78902b11d861138d0a8e97457433c915e8e832e5c68e8cb91abe054449d47379832208460b47359abe1a9c60646e98dd22c9224bc49717391c761f28b308e2f47148fc46f394b60b42374c6a715e11b1e239846d22c50b4e1fa82d2892f1a9c5ea401b892e006a24ac49500351246248801a890b121400d46a78d8e006a243c4870035120e241801a810f021c00d44f989f2006a280c50100351206240801a88ff11fc00d443f887e006a245c48b0035168e2d1801a8b37166c00d447b88f6006a23cc479003511de23b801a88eb11d400d447388e6006a238c471003511be237801a88db11b400d446b88d6006a234c4690035123e247801a891b123400d44898912006a15fc3e1057d0dce36a83728ccb0fe45c2412593020492323c62717a119069fa8b388c5324bc31441078e4629d202ec05d020d18c63ba87b28c5f19844c1416f8ada05ba302c3c7157916a634392528b3b2d7c62f458783f2315a29fc56d2e290b7e0258451267614fc4a5854925b60204391874505be4e1a077c1b901dd15be1f085868807100c67b45538e4627d2296cd491042351a284c39d180913de6438821190911f61ce839907262f92151d01905463d5221ec59d1abd0a9e34382a6820b004c08244358f2e1ef21e8c47d00350ce686c90df0ede4372113c5a900350216471840d1a3a0e4c0428d7107ce10d43f8843d172e13dc6418867164a089c62784d11516474c6af8d5306723512113cd1d010a10d427b843d172e142465c852d044e21dc1e8452d9906) (q (ReplayFast.packedGroup 6 0x55ac1d3860c83eb17f42a485370a8e5b6a0f3c1f50cda37ec0f381f70cda028456c41e786ae11f40f381f714f1079e1d681f703ea140c122808303ce19cc1308ad90b32183c1ff859f136a51d410e80bb0b423b3c3818f6084c30de4286424583ee181a0f3c1f703ea09144be89af1342079c46488b9058a014c207891516de250a122c1f7058a07dc0fa866d00a6140c1d1867304c20914085817f14c237ec29a4261aaee39dc08b8fb104c24a1a122c50301060e8c339956306c209148168eda86c3042c3fb86731506201446488b91bf6208432889f106c2234a336c1f7010111f60fb82c4869311f41a442239306088a01cd22b0e562a5c01c465194c214d64108a54845f1a3c11742b18a0213e46a240398a6a44ea006c2b10d061b5c88280810562003486c86830d0e17a43428fab0d120ac4840800d04da43a488480390ff20c944498a17129214843cf4039807243a215dc2bb188118e6891913f090a3c1210cc21922c5059e0b390e8807300e486c8739221114fe891913108de3c1229acf0d08de44b2271c797248912de6778ccb105633b225acd0b1aaa20ac6a9443f844e1d841c98cdc86370d7c18d406580ca27b211cc2390ad90d061a0915b1e2611e48a7434186821214237917286833c842358f2e8447238c8af400d852a0ac434390e90a6a38b48808ef31c5e059c958903703363fa4990800d09c60922006c2b10d0e0a5429a91011c5a43a40b38ef3256240dc0cd8fe905164c8471782230f9a0bac17b85ef001a31ba124c4dd1606264a111c687052a14d4158910121d23bcc0b392b1206e066c7f4868326423ed20edc2bb1d2d003600686830d0a3eaa006c6d705620a5400681da84333cdc242918883b7076c1a88ef283b72c943418b270df244120b3c7851de5003621f800d062e09b4336868905624204111889312920d041d086850d0614fc0b3837d052a1b5c0ed8e2104323ccc47185ab090a501c8c3857b29d5086634283170df21e7c88441db868207ec21f800d062e09b433686890562420411188931292129434286830a7e059c1be86d703b6464c49b879e83b71be437e8c50801b0d0434482b1210200340b3837d094a0a5434386830d0a154410c88e30d3a12dc37c86fd0c7212d412481db0cfa311a0edc0a503b62aa225accab014a3082124c94b065211bc75942198d0a003434385510562059c1be828b052a1a0c36b864f049212dc37c86fd043204bc7ba4219826a07ec04c83a71b3a12d410c82f705d63eac63b44b5831e085c62242198ca2193c064857b04323edc3ae424988ae0a5479984850ada066c9cb9018801b1a0c34282491f560032124c2b10d06193c1a08249052a07ec25a88e3a2ee11bc79944b592c65c84082906304723cca124c6d702ce0d040fc84a5052a0e2c158864f096a1be469081fb0492258cb9081050192165c3d18cbd162e247c6b24249874e059c37e835305160a54158868904da4204124888d113243dc23792f31dc118e674f846f1f210d0636b808082cf1b5c47186850d0e0a541be81671aa60ac42a8843f094a1a2413690810d3a5d442cb81fb172e18e41d08cb902a20d043c2c46f21ed18e63278653074e1f9418b86a10f0a18e20b3c6d706fa12946a9868905621b5c47186830d0a3eac14a86870aa22ab44b181fb026a004c0039733172e16ac710940729d60e8465c816702a23fa2455c17f11550ac636b80810d061a147d58687056235c404085e9061609fc69042b18dae1a0c34380810bd20ac4185882b19fd0ac636b86830d0e020434289870bd2351427c8b251f560ac42d591e321de13e4592808109620df46a98551170633cc43a896917aa320cb5c8d5e930f02047d587711ae202042f487711a8a12bc3fc90f29307260c23484751e31260e8aa84811e4d25de5dc817b198d1cbe4ea8d6085c30a9439782e08e03348461a870119fd259e246896692e71234482922b2329259e80d819b20c9255e51f83ac926f20ac67f8937186925563bb85aa929b3adc2398eb09297403419491789257252c495848108fe3c224a5d1231e0a121c8a0492b9e021234893474ba0c2120482a46ab9a161d7cb798cff12560c2c3a541459c7a0512324c40715150c6e32486ab0636255a3a5c37d0e9524fe04481b492770f84268493988de416249bcb6d156a16ac8f18c64925f26ec612492b9a3a30d437e8cfe8d3b1a748bc8f3708de458a494c6db120124668c5890f89023d02485c47f090e3cca482c481091645a245bc65b0c9e01fc21148b5a96a4b0234ec69d22ae11d478e469d89021a723d7c4f501322a7c7fe4717873a1eba304d1471e1e11d489e414197a618240a045cb872630aa2e4c717102d16362538b468adb461c8bb973920c506b62e485cb116e22d42ff85fd0d2207f431e818d1c6216340d6856d245622ea47fc4f9076906b60398097267e0e840d6456d916a18f491b8691116e15b42e485cb03fa0634718858d09ce0af2475c91b0a591a464758691116a48dc31e85ff0ada23ee45d90eb220204cc7bb88f3896214b2475c8b50ada15741138c4311d622d411392370bfa1602475c8b50bfa1d8234ac5fd0bfe157406086b312061b7c34187370d2a089c3b0858118851a560448f152e9e14b41be8c428d2322d491b863d0bfe17f42b685c90b961574915844d0d2a) (ReplayFast.packedGroup 6 0x47bc28c82532caa175c53d892d118e4c8c06092951365060604083fb05565d2c06292d92ce2162417782ed09d901f604081490222512c01c8251049e29ec0fb81a300fa060412983fb1099060604083fb2e9603143f996730302263c395407d8102187c8f7807c834702040a48111289600e41288a7b07f616b416a872b2ce603140b6974a829302040fd81111c7600e412783fb03ee08fc0a489b3050e0a0c142819500a62abc28182e48293020401c8111047e07dc12781fb032a09441fd80c5055a05241d381a28293093c0ca8253050a4e8c3bc851d06264c8c0a442ad8102512c15682d584a61de49d182871f8e19a2156c51d06261e4c0a4854b0e5508fe0408e3b049e1f8a0d1d32303450606040861f07f6180c0df85e515ae2dcc062974a8223020401c8251049e29ec0fd83fb055607dc0df8aaf074e04440c085db0bba0f741768b7b0a360ab20c0c08103ee00e4127825304a229ec04081fb074e2abc0408603037e0ab430f8093021a18342f282a10936481c49541118102478c01c824f074e2abc129825107f60aac0fb83c907aa0dd40888d4d1bba12a2088c08114f607ec1fd81f72e9653f406283130fc20ab42498323012618344954039810200e42ab40d9a8160b5203ecb730b1d00e604082f3030204440fd83fb05562abc1d380d929fa39f4495823f0b5a1cac01c83511e0a3c047568f0d056214ac03e4039810216b401c83b50af61bfa11fc08129fa07ec0fb81951c1208fc8f183b4847f40c427c85ea81b302040fd8111074e2abc179818107f60aac0fb841f0bae03641668cfd009208fc14f837316d1107e1558e7d12564c8c04091c30cd618c4a4783b4881b05f476242f3810210340408a7b03f60aac9a08093083e0bca2ded05120b211b4830458b8f0216aa20fc181083e16f42d543239f664fcc9d14181830204442f983230b160e9c2f386298aae02022f3c081152607ec1fd81bf0b5a024c009820f2e9600c44b8946e8b170204206c1fb012d0c8e04081fb074e2abc0fb82ad80a6065446f90308303020408883a70be606fc1568323081a02040fd818107f91036018829e8647020415681fb02220e9c55783fb1ba2512c0fb8603070e0624191880b14f60a5c206858b060228f22c5c0810c3e0fec946974b05963724b288ad2881b020430f840d034650dc0b6438780a606543f1855e86470204a25861f03125624419858a85cb14f4572904c855b020408883a7155e17cca258181055a222c49542ad83020e9c55786b31255060604083fb11d2428c2f341118c52060415681108303020431482ad082e06fc155832307f60604172974b018a01bc5ab42e5810207ec31482ad037e0aac20b83fb141e07dc1c390a305ca08fc15593230c590e1e04083fb0c0606fc1c34181810218a420b83fb0556180c0df8181064205841c3462d93e61bca0c0c0810c52512c0fd83ad070a0604155841707f6180c31695f1145118b604083fb0c0606fca268941070e1af43b44629882e18a441143e185620f8458e46298e9a472a19dca1b0676365a313d1fb0101183e155943b23851836370800d0db1028673084ec810302840404607883e1d42137c4651f4609bc13d8ed88bdf11cc23a8ef68bb349d46e085d9003a4efc00394d88bb32844a0844338866587c85b45359f7e29c4b264431a16211d476c42b58f8e53d43c040a18d9a02846308a8107ce24f429a84310bb2591c3b288c9246e25a452f82b50e924aa4ab8931501ce1f4434189848b6b1b543a145af926a5b4a2d0c49b0c4e0f8a2cfc963000e4e0a2ccd52b12f510c60508849086115be3d881588a6b0284218cc6115b108163bf8a1f0039042e2348ec28143046c10284310142042c3fb8634864b436419291088a1b0d44280812a8a070a8408d81ab0cd6357416593a7251112a653d8251004511f681b87732075103eae48cf2881b146c39d43e186160ac459243af9dee440c245910c86c307140e1802285eb0bd410c435792421b0c62041ff8dbe24040ff4335891611c41e88f1086031b8400691c885eb122c1e88f1c858b209459242bfac724cfa15ac40d1b750986a25867a848b202456f420795da02f456d41ef8c0229b20e8d23106ed033606683d10906440a066d0e9091243b2050c8b1066a081c3668335019a07bc2f783af136a2b64281893d086202840e88a7883df0cd428181ef2d2e10c2119c7ef248e51bc3d287bb0a8507be19a8244823b4ecc50c40cd8102033408e87f715b1047608e850304662a0208ec11b12a216643668207146208140f780cd02aa0e641f0850315b2028430783ff0b3e201ca3787950dee0afc4848261081210a44da8a79023a232a130c50311a2236c2f880bb2942185c02996a10bdd09160f3820683df033408581ef0a6a2b441808821144a1e6c0aa856e83df08140668a3711ba298425481ee819b0334a09421d8d12255a066d2a9019a5452083c2b529464982066c21d0fee03343a4862d020e106cac794eb2ae24c5439491ed155a4e1a075c073003903360838dfb11622b842d780eb032a24f482383a7075609144a980cd111e46fa122cdfb05e90876458810a820f041cab5810a820f0874122895312a225742da87490c52061408390ea848b37ec4588a310d9a2a7484a8877119624f41f98428843b1fdc551872b127a))) (q (ReplayFast.packedGroup 6 0x25ac0b0825f09ba0b2c6dc822f138621c40ac802b15fa225c088879916221cba117c135000e00440b0810d018a097c3ec80e31aee08bc2f285430a6e1a5c11a8168845f0f5c1e285df0c8a39f41678235045d0b2e35e88910fbe1b6c4a2866113860f5c199422f818a04d4003801101c6029412f8169020a0a7c6bb8559074e4a5c9f785aa840b0dcc0b0859708ce4aec4b183130d7a06040d288131a8a2e0c2fc85ab122e028c65c875b00f60ee20e7c07308724d9a09bc25f01b20294086837304be05840518137003a1da429b880710060f1434682ca826f058412f807309be10e423385430302200a00cc0a503f21fbc4ba801d003204d40eb8073116e10e40de401983f225d400e85b10af615c400c8161018a0444052812f026e073c1fc86ea826f00740fc87810e1e08147b1877f0dee04dc26e802b233e201a0e7c1f912ea05a4056801d0b6215ec3f786eb077e0f0c1e288170aee2c0c25081cf05f21bdc11782a10716136429d858d09ea185c2e1453b8e8e3fa226ccbd51aa62e5c3248d1c839f06946a284d9039e405c80084871d65073e0e784af08fe243a0e7d005091a3aba0b4c059075a24aa051c0a5018a04d4b998161022207e414289cf003a25ac23392bb09de1af40e78181094604f440986eb034a038c37d879701ed00660b080c5014a1fbc29d81350086038c00c81c5014605a229dd3e1003a1fbc039843903da07e43f7853a863307e418c467d8a2e16c229dc5b10a764d9a165d3730e490b2698c80e105920b2c00e97390afa580ca629215075919d687a910b08fe446231ec63d0cea11fc23491828ceb455c239916e8ce743a4876847321cd19b62de84b1209e19a623990548ca33b14760847f1d91193676983a68c7f43dc23690e88c7b463436391788c7745ec8c7846d22c906f603981bc8c7325ac14d4635907226ca316c3510dd11896099813101560f62310cf8b08fe3e7a300d7331751032698080c88bfb0df4113915a88ef5b1c06c426188ee09822eac6010bf9134e0d184d30baa09422cdc0970222149a1a0c1310b110cd61a083350682188478a84691e4514ae2cd9151201e14ac8bf46238d5e0e1a310c34108ea12048a8435785a20d5a30fc0db01c2028c2e3448383be16aa23bc483091211da241c48308e20f448a9448389064572307c8251a91120e235917488ef098423b8483229d180e301860d0bb6358a305cb2510562c9a301c2ad0c1a0c047b542f58c720bd424087b285eb3c04245912484331cac54f821905ea3cfc240916a82473de488481231df91806300847107a2439a300d0f708d643a22ffc0cd221917f687c910108d243aa130c26122b64544239916684c309848b9846d23090986234847f22f90206130808083df07bc04045e98bd202022f9d1dd0101179e34a808083eb07d404045d78f9e02022d9c5b30101174e32680808b27164c04044218842020212ec25d010108b6116808086d30da4040400f801e02020f6c1ed010102a60548080806300c40404125824a02022e3c6d3010107860f080808b5b5134040458f954a02022c4cfa701010fb61f680808abf174c04044f189e2020204ec09d0101155e36780808aa3498c04043318662020222cc459010102be05780808a3b310c040429d853a0202281cb23010112e66d2808089571f5c04044a993a20202249c5c70101107e61e808087bb374404043a3897202021c3ca8f01010dd68d4808086e725840404367947a02021a4c9fd01010c8e354808086435d2c0404313a5ca0202179d20d01010bbe7dd808085db4b6c04042e5a5aa020216ad44b0101085610a8080859b4a0c04042ad8c3e0202142c5ad01010a0e310808084bf17f4040425b8c460202129c625010107de0fb808084a318fc040423f8c7a02020fdc603010107e63008080834717fc040418180fe02946ad416d85fa0eac0af41618c76020202ac0810d7617fc02a8c3703a9056e086813e82931acc306413f84be513a096c0810bfe47a409691a8827b04f409f8f3908fe3d1209fc4870902463a09ed1711e3e12348b2411183f20202062c1fb010101f60409407076901d60a084fa80931fbc3958d9b1af6159c3ff40398102180c0df82ab03f60fec01c807d022201d4b0b80492e9653f419080c5027a105c18783dd0bba0d9c02c8d851ca225ac23a8e4c827b09a4327845105f503669a380808093020403e81fb03ee0fec1559323059a01243074075810207ec09e807d0072096c1a483a300ea01e4009811107f607dc0df80d914ca0ff206cc053070e03642af413d807201d403e825b074601aca7e8e09069201e42228007027a11cc23a93831e1104f6040803903f601f403c83fc8223020403e803903f60fec30181112e9653f4190813d013a0ff209ed33d00f2368a088c08100720444003807900ea083c5b985ad0e75044608880c500fa0fec155860f02c2256a088c07d00720fec0df800b0026146c09f815b027a0444040861f0d7e1b042ca4111855609a420b8a0f095619d40868713156101f6040803907f60aac0df824f022238ec03e95dd0fe61e441ee82ef05da052444884ec8293020401c8251049e07dc088814900fa38ecaee818123de1464129965514f61cec0d1860b02da01342a841a3810200e4128824f03ee07ec088814900fa38ec1fd95dd0302) (q (ReplayFast.packedGroup 6 0xeb41d3800d051603dc8ec872b118a447a242c48508d2120477844859dde11d48734479870e48aa19cd0fd08d243ba198c06d16064aea183c76d220508963af86e1075a016419c4223875a016486c41a7a7fa16aa02ec30700ba088c0d3922b2dd6011c17241a79df20d44198825f034e3be423a8479230e0a1402e82230a8e0c1c9ab90190a6e3a3471c81df02c208942f2819b20c61a1c17284a12706065c2c783b48663017487e41a784be3be402e8223060e38e417a93570a8e14dc14283311d02404c0ef811102c217940d391370112066c82e8797032a4cac9c193ef240212742d582b90e6d0cc677c84752209089602393832dd60d5426640b58416053405e80b510762254112430780ba0c1c7938f3308e63d02183c307091a11d48c04307a31611ec8bb405d84720174485891884730174183823906623ccc1e8823f1e790cc602e830704721214240823f230d0c1e6cc84811d1908e611c8ef8849323fc296423980ba036471c848108ae165c359856d0506066c80c860d04921df202ece3904720c1c02e82ed0bd2126c14181a313a615dc28e405d84720174183ce931ce21a1c4fc405d847201748b686b3060e13743be860c860f0174183915f120a08e48b692b120ae0a0c71c8331158a122c0cd8249200d122e183915f047e2412198ce3909bd01761418307047238e402e848f066248ac8c5848b12e6137e11f8576891f38e46e2859f04be462c2f2848b0a6e465202ed207060e08e426f84dd091e25ac6e2859f231641d424591950a8e4f848548fcf232e433c8cc901d00ba46bc42d448f8b9a0c1c11c846101b25ce414293e1245640740cd9066860f08e478c8f410d0e0c1c226845104be001c4b182ad050a0942183c6871b3238e41728459008e4cec29b82ec847308e478c83071e7a122479943079b321b1471c83070af6447411f8f3316061dcc7a3877729724dba183cd990d8a38e42c1896b1dce366471c920727c2371476a90751d72097c2a3853705064d9c7a485e51d4e216c26e888d0f563d1a11cc48d09e202242f3823912d6163490393e11b8a097c2a385372032066c246848f08ae38e474690c92102464c2b6936710b61ae47e6888d23222264183458d9c72163211cc48d091e115c71c82850ae208e4746845884734f84226864f0471179e246848f230d163674685838a3a147e29b84588a3b0b9422c80472676194c3278a390a3d13c6246915e823f36f403693b31fd237346e58fed1fca3d3c84e83d10962189c7f58b1d023e07b47d244d389a611cc23f8ffe89a740442349004893f3f942348fe688d70eb402c8c4b1fea11cc7f9443f929a3aca21cc3d724550f9e35086a3090211d48ac43af8c7e440a1b3c47b08e63aca1a0cd230a822ef216fc3e707ca2e3a109c2cb16b903361d68a95075501ce16f80cd00e6010449982130626248c1ba421380e60a0c06680410426113a17ac2df00e603349d6909d02620dd20d2c04103490b7e03980cd059b01041b981a594ae04cc2544073819a01cc09a820d01b106160888bbc8193344c5048d6480e70324273807307ae0bb4066922b030a41ac0d294268427097c12840c980e604bc08880cd03121a1c08182ed0006114422680c909e2097c1b38ee90d62084a0cfca51120103260c4868708a20a9c00587970192122c2388eb1033e3b0a039c0731de9093628b845880e709340398111019a440424682df05ea5c8455687970326193c748933b059a145c0e742f5825e01cc00180cd0b06137c1d7868713f21164198922a85bf4404097824d00e6000c06682df06e612ac4b382ed24550b7e0398aad08ce259c327828305bd093687c84752201083612f81a327e90336066820c843f291c189419190320dcc94f40cd83220332106d101043e06460c881490ba905de7cc8f8b08d23e4a079c0f302ea05dc37740f3841a20ec41a88a110b209340bd80f2832322ec099819105e90c368018f150336414a17ac341066908667c8846b1f11064610c84d305ea04d40c8909c85eb0864098833503222ab210fc5ff08fe43aa10cc2190506094412f9571097210e410f88eb21d5087e13080c100da0864141825104be12e4ab884390a5a1dfc95d855d061a136210cc0c10266189a0c8c19104320ab4128855707ae1acc36f84390d061a241ab81330bcd086635986df0d064c520c8c111093e03142ab855d07ae1acc36b82190b1a55ac303821f044e2f2c63a8cdd0a3a2e2469d899505b6311465481910c5e075210fc58d2ad60f5c10c843f0222031417a8d3b19aa2f1c10f8b7e8b1b0f5c10c843f0aae10e429682f585ea0a5445d42f5a24a0bd489f84b102663e0221fc2ad04a2155c1cc843f246e1a44a6f443f872610fc66a8cdd061b0df487542198dae127c1eb858d2ad60864557862f05721cf44c28131117508661eb849f0b1a55ac3b085571a42044406290eb0ede308c322864904320c343d74649855a18bc15c873d297247e41e483bf1da60a44a8746458ec2052c701817b177916362ab87611a4204441568251018a23ac8b58a9f16da06b46658bbd1a461fa4685449f8aae0f5c6f4849f2552155c47d44d99aae208428e449f8aae0f5c6f492a90873089c24f876087af097c06c43338d5e1832167cb9117790b2e0bf817b165d08be49a845080ef0814036807706e6) (ReplayFast.packedGroup 6 0x344065947f28822ffa02dc6e113be0d0c8f68e610bd101462428166807f00140978161254900ce15d83ae804b17b40e1824c800b0b4c02885af026600cc02d84691ee20b4c0198051050a166c2d7805b08d240cc16980510b5e00cc142848f0442001c012803d007e033c02d8131086e00142348fc2800b082c3af811b093e026c031846902720354002883511fa0b6442c88e10a0e536407a845f096605f403290c121861a0c480405b850a0144110803f019e082c01e802505a616bc24781330262166c0198521016a134c339847f0d023f2c7ca905b0962026c02d8139107e111a05ac28500a20b4c2d7848f21ce0b4c0288133050a123c110803f022200cc2cd85af072202d40678521067203cc0ff866f062e0eb205ac2b70da21a0c05a40f3850a044401980510b3604cc169848f067207fc1d685af07220884a6e8007095e12c40ee8db101e61a0c35a93fb016907fe0288221007e0b4c2d78285091e04cc2cd81ff1bf21a0c11b86d100b2122e0a08c4086730eac17e904306723df21c8c285122e37bc1d6805920863df40ff848a84430b4c02885af050a123c09880330442245c1d6805909e237bc1c8448ba2420ce625885ea8443014416985af050a123c09981310066088417f8339072318ac36f433985d61dec1c88339086f11a4339439188fe19ca19cd15311e63e5217fc7131f790bae1d582fd09e1088616980b500a216bc142848f0066088434182bb8ce611a423f90fa844705f406442218b5e123c0998781277e02fc06741dd9f1e11a47cb40bf817e0ce425982ba817f3dc42348f72816b02d494581dc816b1dfc1c8877c80a30b4c0b0825f00a2151c29b8549240e02d41c78935075a0eac4ab8135122e22a41e283c70bca1384b02877c80a300cc2428033050a058406282d3091601444b58aad0d664ac44b181350dbe5ccc3418689262a388449480cd04de1cda028c9171bde0eb402c86df0d6610da019c2d3018a0584142803300a2122c11089171bde4f4c05f422185a600cc028828502c20314245822112d61acc36f86830d124c5400b8736844300cc0288166817f0eb402c853e80a300cc169816104be151c29b8549240e02d41c78935075a0eac4ab8135122e174c1e283c70bca1cdc270801704421dfa019c2d30b5e0b4c02882ff220600cc34180be806700cc04a82850b360bfc1118917220603ce34189010dbe08ecac28f4b07960332019c2d30066014609987810efa1abc36f86891bf22494b658c40806701ac028828505a6123c09981310b360bfc08d9103206e3f147ba90e9216643dc3ba809b00661ab417580f2891f01b424742ff85a6097c36287810efe1bdc015849716860bfc1d680591ca20cc444e42ff8d8a0b4c17f891709a355c439b449785fe0b4c3628f630f0203140b082850916151c2a49207016a1a344ab83ad0756163c1fc873689171e0437b802b1ec61dfc12f801d03ae05a426e92bb0d7204d4008800701c61c4c3bc89c32a550bfe0448ef30d8a0bfc245839d01120b4c3c086f700561dfc0628111050a097c2cb81331686125c2688bc7166617e41dc8bad122e2f5c4108bd90fe20cc41d744d1873a101c0bd817d19c634f45c691d3189202943bd80c8892f097c6f883310b79122e16986c50f021bdc015877f02220a1412f8bfb01122ef46898cff02fa0bfc7628df102662d0c198866d1eb50bfe04482850b363bca169c2850b2e122c1698d1d05fe1a9c5fd42ff89161b8488142d389a209e4370811105fe45041d683ab122e16ac16793ef26520b4c83042ff84f21cd424b817d2e520bfc442891710da24fc5ff44d18dc2440c11186a7122e2ffa245c48b0c0e1344185827e89a30a1424586070bce04445c183e5059e18242688d608c1313444ea46079a3a0c2c67f45e784f20c2c2848cfe89171b8448b8137075a016409880b509e201b410242d382fa1cba05ad2070a9214dc2a3825f0b2e5b6c02c80b50dc2057c5c18d45197217e40a89755077212347fc40b584be15242a385372db601640888285045e001c3cb80411c1202d42cf848a844b05842a48547044a179c02c81011c32034438c82d2844b0894086844b0a6e056c266860700b2179a112c5490a8e0f4c1e2802b0cee1bdc9d88059044a38046e78bb51cb5179e2a3825f02c217fc2f3815f1706182431183c50056396c40380288c4717fc2f3811102c2057c06282851706182424b810d089614dc2cb815b099a1d04303c5490a8e181a304c44b0a9214dc2a38ff91cae39540ad84cd02a232e4303c1011c320b4a2ffc4490dbe4c2431140b58a92151c1429207022203141c78935045e00943cb8041088a11cc23a8f091d7e3ab47868ecf1d3207fc2c680630aca19fc1948213016a17aa2f3c1610b9b1e043bf86f700561f6a278c4f108d211fc89a458d8d0e4c2448086088b070d2c1a683f5248515b650e8a4f0d6a230a278d12708e6448226fc1f91b7d123e84e848ba5761dfa229c0f7090910de21b846909023c0a21bcf0108ea448207bc23f1f6a03da02bc385052e09bc55788b503be015a07bc6b30c1a1df427385b10af604d4634823f018a4ac407b8c0f0e9a4c5421b8dc1204a003442989f9160510de95885b10af61acc02e8385155e114c9608437052e1a6c581445383be1ebc2968453095e3fc207bc6b30c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x4cfa0c6c3072209061e2f185d12dd65bdc91541679c123abc23f8eb6807f00fc82889391d8900fe01f84750902413a080c47f08d2416a06fd0011d6611bc80640d58cd216f2065c7810efe3d8c49a86bb0e46132c39440899d9211cc762405b800a03549f293910186016c08080f90afa15d40c781870112037c0df81fb066e059c06583b509f214b4063813882cf001406a80df066e040439b40df81f2016c0c680c303f9022604480c301bd032e7989081183e09f41b780ca825310fc094901108ea405a0b2c28309d104a621f8367091a4032080c05b246e03e202dc0d5000a040402d81970251016e0b0823f0202030c06a9391000a15f42ba857f00b6059c0b2833703320cdc3f781fd07560bf40e081e9250e132c2f98acf08d5059e2bf80051c0e4ff40fe83ab07920efc190820114cd059600280d52722030c11f857f00b604040b292af095105960f483b507560bf4943405ba7ca113c2268975000e4abc32782691c0e0eac02d415b898a41aa080c00501aa011c99d865324ca4fd4263820d01f215fc5c5800501aa4f94061820d09764fd426392eb2632077c07c810115d215e2080c3d5078e0d3c1d4832729be0ea417e8a9f1cb9030e06a80050202030c0ad93f5098e04bc2a8415b82224abc094c4a9089d030e00280d52722040409485750afe063c0618047047e000c9f7813900322a242d5413987060b943f986470219030e559844f018612a2094c55f089e12a40978374820315f4b9087a71b8a193c189933b00164c0206ac0d502020444293857d0065042e3f78736820348bc06a40f9800a16c207ac7670c8503ce0798d9708fe3622079c48d090239ba06ac005003a15f42d840cf8ca21d2c243848d20a100fe0858ec0800b001406786e101aa0eb407a81fd285600fc34487c7279900fe01f8005012e03e406a83ad01ea07f4a1580ad07ee058c1d58309122e0e2c06786e1050a014c0b08597069e1ec496089010ba61abc1f383b50e6e4e1c079852d09f23c842b28b3681f303541d6800501ea07f41fb8163019e1acc9e992c1043903d606a83ab019e0a1407a92b1155a217207ac03f000a025c02840d5819e00fc0028097050a03544b582fb05c64b0436f805905fa1a746f78683046e5894184805d02c6564c3fc861f1a42305c26a88010a11035601f8005012e03540b3803f000a025c24280d5819e1b8401f8005012e0a1412f86b30dbe194c6f786830d123ed470d805a819f00fc0028097050a00740b48917019e24ac17e830901aa0efc20d841903fa50ac0b180f5068d0356184896b2906569a067c005012e00fc0b48917050a00744b580cf01aa03cc08040d5800a025c01f8169003a0eac06a841903ee033c142896b02c203e454a81e90f4e1ccc48b831309de128c4dc8165002a0cfc02782c912a903e61d584190382058412f93290d7a06f40f940d581aa001401f80cf012e03e40b4410186761cda07cc917057903560028097007e05a40fe83f702c650ac0df80cf07560c2448b8285003a25ac0b0825f0f4e1ae426e80d507120f3c2a1895701eb1f1c2c540d58db60db44db934513860abc56a40cf8756001404b803f02d200740b0828523c6106c32a93ef12da1d3c2b7886703fa06fca15816307ee255c06a8235212d02d61ce8b1280fb11d423d9060807f14dc2a38005012e097c03e803f0fde245c4e781df1c3a201c1d68059098a0f142f2866b04b603f201fc07d0a92151c05a94fd24ea00fc1d683f712ad00fe03e8549016a53f493a81bf089200fc29b8547000a0a1412f834d00b20d9406740b580fa112401f8285000a02d49d883ad00b2033c09481fc819f025c39b85ab019e144a05ac07d0a9214dc2a380b50756040430283f506960f4c22c40d584b6172205ac07d007e00142a485370a8e0c2405a834f24ea03542d5966b24e9035646c81fc816b0f141e3845880fb00142a485370a8e097c90380b5075a0eac4ab89171da622a41e283c707ee0384079807d01ea14b41d5825b0caa03549f740f5a1721f0a03ec3ab076a01f412d865501ab4ca42f281fd09c22b9a05ac03f000a025c0fa8059016a0f848a0862d1e0902d6002809703ea0164903803f050a152429b854704be02d43bb81df01aa25ac06580f38112037e1a88af081ab001404b874900b502d604b8059240e4c6434680b5019e09d402d87f115e20d449438f6926ce032a067c96b0196022439b825b292a174c7b340cb9e0a3c0c2398f08816b025c16a9023016a144c044836312d610fc7868e990652037a05ac0b515de2b6c58e82071c6902d61a8870b1d3100fe142800500a615242a3809704be1b8434386df1202196435786b5297217fc9039383008e00fc0fa80590b1a016c40383c1077e19ac1c0853c80b714b439b83b509f235a201fc3ad0756245c45487290ef900160b08005007e016c2a385490896089405a86e1260e1abc3be931f019502d605a800500b6089422585490a8e00fc0b087812cd6032e8369275027e0f1c4ab40b5800a016c11283ad122e0eac224844b007e058405a86f70056056a05ad219093a163c2d5406589e22292031c3ab05fa0bac452405b800a03e401fc00502c2034401f805b0a8e152493a9309044a17344ab810d078a3f6202dc00504be3ed401f812f050a0584002805b0b9a04cc0b4891712d6) (ReplayFast.packedGroup 6 0x126c0d180370aee0bc213ec26d0846068c03c86c1075247a420d85e90dee14a424d827d088615dc4b5441ba66a030213ec5e90e361c44136842304fa370403c92fd26d616aa01bc7eb006d0ea69e993070d0617a213ec26d08461b0413e930704da09f421186c1245217a213ec26d009a09ec0d1842300f24e9499a91e8809b108c02683a884f7106c232827b04fa3bda20dc41b08c9108e1ba92dd070d106eb1f8eec85eb165c27d81b710d621dc04c8019026a3ab403a80ad075a0e9c0e494a9169509fe3b494b482d7097c002825082cb14b413f816502d6106c17a93150dee18c4341802b1bb60ff65d585730dda08fc349416b8a5a096c0b2827f0222106c17a8a4101be0014055800d23f21954a5c877d077e0f2c0ca85eb2b1e1ca473e816b007e04cc22d416b92d62ab42b08c6e82cb09fc2968dfb084614b413f841b04ee2904ac594252c363da49c195150e92545c95495f3007e0f241df81652d8e1ac42f58591001a0eac0b583fc88472c7413f852d04b637ec7b2841b256209fc2968dfb06a2545c954939f0af617ac75e441b84fe55c4296406380e6018c2ca801d0bb6061431243f584b6174c9f7868f25390f5e1b99237255e113c922861284ff351413f8cfe87a30e6449d43a98bd21f1c313438f871e1dac3b99114871f440c3b3910687131a2c3c4934512da1f921a4c3c107920d22178c96b06ea0bc41c3438183f225d219bccf1104a332a195cc3f17f50c6627f80b92b9256c2180c301066652e2188c6f917310c3e5cc87b716b50ade2fc83b884e354dc38a83c50efa02a43c04239818a014a115cf132d323e220f5c5190a2a16c20cfcbd7057a2ef20c2c51b0cf905760fd91fc81f70ab46c1944124164f92074c4af0a59037e2d88072815701d431883d7000a0034055829501d2037c88f8749033e54aa074c6af000a0034391816104be03a206fc3d7000a00340b080ab074e174c14a80df022201d407d803f019205f4164818481f702ac1d383d7000a0a2c148829501be0034062825f00ea18c42738963026a447c08297330a2a0c44710855914420e22055c0df0d5e0f5c002800d0e460584062825f00ea18c439680ab02ba25ac4b1909d0b3e447c3a4823909ba001c08285151c12179407d852d095e39220aec0ab01be1abc1eb8005001a1c8c0b0825f00ea18c4396815d00a203a69c1838f0a6e001c00180e90269057600693ad011e1f2c146813301f6056616883a881f703140888aaf0a6a174c1c280c902361efc0c2832907a102ae06f83d702ba02ac07d414198820cfc0a040fb87ae07d400280c500a225ac273896328aa1612055c6af000a00343918161011a0a4c099813107b2000c07d8851069a02ac3d486f1057103ee251899281bf0f5c002800d02c2031408880750c624ac43cb81950ba6037c0ac843501f64a7c949854b10fe16120acc0750c620f5c00292b1001a058408881950ba6037c3cb84510d5e0564028819386124f2c138858282b301d431883d7000a4ac40068161022206542e980df0f2e114412f8051011a4f2c14681330456064c168830f0e1205641c08795082e0314088852d0282046c38083d1066e2db208dc39929bd037e00681110f2e11440ca80c507420a54148828b086a017406f8701023618041ac40df819214b406282b70656037c08d8d21030a2db42fb84112e8e326208dd4df02a220a206fc11b01be12bc7ee8eaf1fc207ac7ff407583f202949a191d9078a01d405482f480eb01d40ccc1f901ef16c406c407587ea02949a181f9066647641e283bf078251bc0ef86af046e137c3f7855706e61b7c18c922b08461e2403a92b1066203dc7044075a4560144146813307022abc03a819887eb02949a181f9066647641e283bf07821abc11b84df075a0e9c14a828b00e602a491584230b621f541c492b100a10f463e98b708753577c2454397850617921c8c043072e038a0c9c7970326530c298410382061542126c1f9049a47621b7c3d5078e227c1a7436d84b6174c104823b25161f94a5c4367a7de4ff41d5971286c7237c4d28bce86972e246858d55188a34ec4ca8c74867f172c61a433b873233fa19cc39916b50cde69085fb07e61fec4af896512d2211cb0e8c970a822e9a194c4150f8a1502193ccc319b2208466b42198cc207c493d83c113d105de0bb821908e20f447c343178dce188424483d11f190c1e25c824885f713e41be8e3285d71a74b7582d390220b4c23d84731e6d0b4e795848d22f109ce141871e807701cc702846712c6193cb8d80c1103a00ec2c94269a40e295c915842d27ea113c226906b00ba001c32781df0f7a279c3fa8a9704d209cc57842c997ae0af64108bd885771b6ca8b94ea855f3d341da4121a5521d240904271a5a2230a078c92925a20a3407885ac849b0efc9fe42378cc617ca11ac23508ea123473f42359b2e11cc6c6422583461474265944f02b6002c0038bc8844311d4138421f90aa363a10ecbc908b102263f8937f297101f603e8088841b066c80b84872001082e24d8283158a0e1a103c5e90c4e0a74097821e83ff04b49d9862683bb40dc81a846920650406822904308d2410206ac5bd0202035482741999fea3fc42348ff281130224761407d80fa416c2469058831b06343b987712225065e40a876d20c5063e04c820f018a)) (q (ReplayFast.packedGroup 6 0x4db488b41db904a32640a88b6c839b092c124406ba1720912017c06b005d041632e90228203351415b8cb8811716945ea4035955e0e9c032402f9f223e5423f8f868017073402981db006a08840e684570b4607fc00585b104c20a4c2c4806727660364b63877506ad002e22b81ff0506076c01a8221039a097c017938f01b2022c14a828d0daa1dd415c84ed03d6019c9a093b3267e002c2ac930103e21e2409087a9070a2abc080856502fe2e54193408b84be076c06c8035039a115c08281f70496022c137c2d5248e0ffcb4c852284972904ac58276820b07340fe8dfb0496076c0e681fd1bf607fc22b8035267e26f4082806701aa217448b85650fc6092431d424b805e1dfc3a2825f01b2115c141938f03fe022c0f8865703d61562045c1db03fe07341248457075d00be01a802f04421e0414986d50efa1cfc215877d0e9200d40e681db04ca0b4433d82491ee901ae7cd846d1f1100be0ff8035039a115c0fb806b285651bc125802f09c60352017c1ff03b600d411081cd052a0a4c0ac82d10efa1d243a6958b005e092408d808b1869092e22b81ff03b600d411081cd02e605f43c0829505260a3436a815905a21df455787490e9a0e14ac59345005e02fc08d8325174d01ae0e6803503ee097c22b81ff03b608849d98067256a13b413b874500d64d14991855880d707dc9918457276601a403596990f020a545e08385155e0b0a0ffc0350b5e076e01a81cd08ae0a0c9528067268201040ff4035839a115c0ed803503460a0c9c3849b0eea135c2f496fd1ed21f6a01ac457006a0142091c1fd1bf60ed201ac1db039a48ac3439383000e048c07c86d50e462bd429b8034824710e40ed403583b648ac12f82830bca076c91586872e3603e413685470a42481c15384a105721e0c125812306a2119401a8eaa8497076c91586872e36481c9c1843b039a092c13390a30b760b540e683b484cf1bdc58e849915ee58140188ae325e217e44c6424b838e0b4457b41db88ae062400e80f90b6214dc2a3825f03b608d423984751b2a116414185e5094208be903829b05421dfc49a822f14fa1d340038d9306e248020edc457031216c400e8549025214dc07c81db1e623a2c7448459240e066c150829b00fa110411741db88ae06242d8801d0a6e11ec34f8d911b1e076c22c920683b706242d8801d0a8e0b4c3388549025203e4136875f2102092c42d41cd835607342f78ef308f6440a0e6c1030356115c028410381be01cc002800d0daa1c8c0d5826d02c2115c29b85470a92040c16b81112592481c3cb81cd08ca39d423a81db1d7a3bf4755828b02fe216c13a91af25e5073606f8073000a040c12f81610a6e003436a87230dee00ac2f286ed05720b5c0d592c902221e5c3ba854904da115c0e687a104321f8c1a9826706e209bc13ac431216509be16e92f284cf382423a81db9dda211475e41cd81be01cc002810304be058429b800d0daa1c8c37b802b0bca1bb416b81ab2632277c90387750a92151c39485050192195418a83a7052d040e06f810301561df2081c0df00e6001400686d50e46058422b81cd1fb2131c081827c839b4eec06f41c780ba249423a81db08c906ae09880730356058422b92a50b5d06ae22b80df025a06ac05580328357115c9cc40e3813a096c06282cb165a1d2432a409d813a037c1a1809d07ca01cc3a480b5816a1bdc01580f90b6a08fc06f825b038e165c3bf94b90caa47e4006958f0fca154c1e483bf079627a40f582090f12126473e81650ab217e40a581cd10f621e447c886d01c646fc98d80ad0716072c25f8481036d038e0a583a7155e04140db846700f60b8a05ac0df0efa02ac3c0409d97b20af45eb811105aa02745cf8bcb122e2eb41cc87dd000a09c45e3840315862edc8e68ba4813b07e406c81112b9621e448381530b2e02745d695570b3a2f1c3ca837d0a650276ae58877119610244d4404da19a348c2b58bbc80270fc4137804d04f61ad4136877525ba1d343a495631b82544c13389e50b1242940088013000e001404e80c5006202d402c81ab076902d613d830907ee09d41a38455261a05647a680b4813b001c008963903fa38245d480e3013a0c242aa409d8b62027422943f184de09ec35a826d075348a43be42f184b6206a13ac3092c4a173cb77422587e6347a110c0f900e6025a10ecd55146a2e620e2c26d075a10ca09cc3f11692348207fc5a9012e001403940fb81fe04d2066c49b034609b41768005019a07040e281bf038614a437b93930bd2011c0118c0f020607f2066c26d05da0014026849b02720e1c2d880cd203e08742a293e5183e088407d40cd85da09b400285b102720dd4026849b0506068c9c985e9008e04bc38196fd27ca12ec02d8275183e0eb411a845915ae15cc48e80cd26463b4a10ec375034647a4381801c82730bb41368005181e013424d81a3027208949d2821c844b04e4176826d000a303c026849b034647a499a821d93b6087209cc13905da0134136942913b6061422c413985da09b40028c0f009a126c09c800b09524cd4068812f0bae0c4c35c83a9288104e61368005181e013424d8283034620f49c986270a8a276c1128bc90271013614181a304da108c03c827d009a094213ec1c3000620f457a404d84da108c03c827d274a1b041d4804d1b82) (q (ReplayFast.packedGroup 6 0xd8c4d181d1068105361c580ef155e028401e8373029a55c49548343262a0484ac78a8726360db20a6d4eb255103bea8b8353014200f403981610b2e0dcc00580c5022203240c580ef024e053408d8427084a0e6416487590376186c0be97291106221c442888910ee22bc42183770ad21efc2dc850f0a221b94a95805f029e314c5cd9735054a02b41de84fd04221a644a787c8829f20844078c512542039c4bd91ec829b062c1a9826d1a42348c5de8b6d068217ec30c81bb02fa10541f9888511125d24ba388430296053464c839f06ee136c45e87bf0f8230d410886e5077a0a9402f40ef807a0dcc05080c9018a04440b291cd00be03bc6908d23177a2db402685f70c32104c0be89ef2e9222cc64c40ef807a0dcc050838b019201cc2cb800b0222046c16481f502fa5ca4442884306ee1efc077848f12d60a7c958838481df0e2c050803d06e6032408882c902fa046c01981dd00a21b5494f8192809b2ef40be804c81430e2c01e80730ebe031408883730a420b5448b814f155e09c405081670b5a077c07783c3078a1adc0548a4882cf01cc138891705aa058412f87a50a720eec15c80750e0a249a077c38b0b5a077c1df86f701dd02861c5807304e20dcc0a7891705aa1d7c06281110a42095c127825501421dfc3be84df0dee1c141c6837b01df03bc1cc8339194a24bc85a8c5481df293469185b3177a33fc5b68c6501de3262050c07306e64aec05580331ec6151c2d7822e807b00f406f40918f462db201ec38b049600f405080a50122016413c832b0d4e0e7406686aa81230e2c062824b007a02840528111011606e404881750732059c5cd8d57197e35cc0a983f90b3a0c243d682010dc6014422e81490a75059e01e838b055a031412580a1014a07e4088808b037205d41cc809104a220945cb879d1aa632e4ae583f90b3a0c2443a87ad040225a437180512c5e11742be81490342059a0bacd2316da342c61a817507de56f407382e683730cfc0a2839302f6348c5b68d0b076658ba0a2c33719d902460fc8133011a000c098838b0222022c05287ef055a03140ba8091049e20e40a286ea81230e640fc80a5055a03140dc8cb907f2024437541b98732170c608882518a632fc55a85f30a0635220bacd2316da342c68e8c350a9e21d44b4962f02e659341708c64814300f412585aa807b092c156838b052e00f4544814727ca068c003804b008e000c24980a102360d3430296c907be4e4a01ec0730b2e0a5c08883530ebe092c062803d05aa124c8dd8175073a0e6415381b90a120a8465241b986fa06e2153cc0b054232a20dcc39905aa03141538131026609747b88339017a30920bac7f71a462db46858bbd19fe16cc418804d219a31943f684150372054c48d83ef12de05d443a8879054a241c45f85330f0e0c7410841c386fa072a01ec297007a068c15685e90c4e2194323812f04fa262c46241ad8c4e116443281c3107902860d18111055a03146918b6d1a162ef469084150c3a054c84a974910ea05cc4b4928101ce028446287d50e564f641e6898a814325a494080e7019a1cdc0938302807b0a5c08880c5049601cc2cb8165007a1cdc1ce8d2316da342c5de8d21123617d40a9909510ea21e44b48907250214bc29980e70b8a1e543fc88c5039602b405e8c351cf20bfc4bd403d82ca0e2c14b80c500e6165c01e8b6d1a16348448d85f502a6425443c89070a5e14cc2e28795153e1fe418481cb263602f461a403d82ca0e2c1258073052e157408d84d906fa43a47138e2523760a9c09881331ee212cc877803d014200ca01ec1ad273e1184198803d0efd0a9e7778051034215f4819429782222abc17e829705430c7c11b42978496031413a8d2316da332c6858bbd0fd2348213acaab0726235a125d23705fa09d414b85b515124aa449a824a852f0e2c91b8aaf04ea0a8425b82970b0e2562150c3490cc90a5e0628275087648dc25b84b5059e0e4c5b68d210bea054c84a89bf10f216fc48387610a5d09d6039923707162abc17e82ad04ea204c9fe936b1c0e0f349548301052e17cc19689ad143e00ca14bc301246e0e2c17e87f1096e0b3c4ac817b031a11f4292857508b109d691b838b05fa0ab43e8857b04ea0a5c15c873d23350a5e52092371ec61e044d68a0c84eb0c04019424b8fa2283439e8666848b381c4fb80e483e3151c9a292d10d7a00ca0a7c3230b62245c2058aae807b15b414988c3070a00f440c80c51379026e91596fd0b424e4a02fc4f718c900a607c826d021a16c401985490a8e14dc0b0802903e2091401581ff00ba462c0c6901922ee464c09881330ce22e0c34f8fcd1f3a2adc0a6814f0d96017c04d893083ff097c2f2868d09961bb45a181fe848b05842d8825f021a151c29b805303fa06fc92385e5059e05f4122868d09964e12122c05d09c6418a0f8c02902c204342d880330a8e07c402981fd07c206fc923844b027e0b3c02e817d09c6419c239905c83e300a40b085b104be04340198537005617940f8805d0d1a0b5c37681ff826e1c820f8c0290056058408685b1006614dc0208183222611cc87e40298b6200cc2a386f703be07c401481ff08e643fa0ffc5b10066151c37b81df03e200a488441f18b6200cc2a386f703be07c48c687f9031a35c20f8c5b10066151c3b886f703be) (ReplayFast.packedGroup 6 0x2feb7e922b05ca5bf4b758007000601cc11f80fb24564f942ad85b1055a1dd40ad83e30d6a1acc05f40fba69a0ccc23c80730a8e14dc0b0860d021a03ec180848281ff071c36840fb85ae060205fc37300e6058411f877d0dee1a0c01580bf2456131438a870707c62eac36a81b8817f1df437b802b0d0600f41b98073003e02540b080c5011a0b8c07d88d5070e5c0c5d4919b2b2e429c39485db017e1b541488237074e026440f882c817f24041d583ad0b2a0c241b5930e812b04bc046c073003e031409a808d012a52e2051c0732972007c09a80c5012b0c4c276973310ad023601e801f026a02b40398161018a0bdc046877f0efa1a0c37b831309de13b4b9984992c0a258c12e8373011f023c04a861719fe13d448d81cb16d902566378b4f18ea055c0e1408f968e310425381c31889023600f85ab00cb0c4c276814900c701cc0518018803f016c00f81f91b7e018c11086df0cb61abc673406380b6007c0529243018601cc01e808f052a0a3436a823700c616c40a382ad026604c40c780950eea1c1432b84ed05ee4ac455f810729020f62031c37300c5007e02d80c300e600f4032877d0d5e04cc11f801f011a0a54149800d00061c8c19880950b520dcc0d590d6812b13540ac401f80e608fc09980c500b6030c032877d0d5e007c01e800506fe1cdc07f89030dbe2c0406686891bf205940ac8daf12ae0f1c1988095017e0a6204ac0c300b601943be86af00e6007c39b80cd02ca04cc36f8df90d120014062837f160208842ae80ff124a0a8c5a3815309b230ba032c0c300b61dd403181311cf201cc11f81310266030c02d877500c60dcc2ae86f700561a0c00f86c50b2e00f403d82930daa1c8c2768457256215dc18984a32c0a05941ec864b2916052c0db886f11de12541be84d91235018e02d80c300e600f407c909d03560a5486b401f80b6030c12d80650d061dd403191f929720efc1e589010526025400f836c812b016c032868300e6030c3ba94b90dee00ac1fe4065a62a030a031c0c30262427a02dc07300b6018c967803280c7030c3c0877f0d161bdc01580730d721c8c11f833080b7030c3c086f700561dfc039805b00c601b495d83730a8a08fc1988e8f1ce611fc74a406380c6030c3c080730c7a15145a1827102e9018e0618073031618f4166819303563a0a02dc07300c6062c02d808f00ca0444062932b032204b404a87ef032600ca096c07300b6019414780c30f020fd432693fc812b00f403d80730b2e05cc0da886b10ee21a44b480c5036207946918b9b1aea5ca4ae58a0906e61602032c0730316030c01e8065059a064c0d58e4c80c7018c04a807301861e0400285450065025611080c50aba01cc00280c30f021bdc015877f0b2e00f403d806d273e139c0b6809509ba4aa411f94a502be0f541e3884a80c7030c3c0813900c61c545a1803280c704e40619571018605d403985b1055a031409681650f0215140988133007a0194147828901aa1574047877f0b2e01ec0af81b1074205ec0bc859500c65c24b6841798e5a1efc8e382090c6a1414208814b036e21a4435887d10ee2d8464691b50f6a34920bac0c30f021bdc0158373006606ac0ba87f11bda088c0d8412d81861e042a2812c8273023406187810dee00ac3bf80730b2e00f403d939f257615741b98571018a4aa40b6815f0272540c323416d8fde07e4198413980e64e7c061877f011a4aa406292bb0ae20dcc2ae86b90e9a1e042cb803d00f6057ca818779027205b451a834a82db2db4413821c82bf2a7c18794df1cb21362061c15f04da088406280730dc2001401e807b018616ac0bc923702d9030e039810d02be09b437080c304420ab400281f9014a04cc09881a5030601b49cf8003019a0cc437583c1077e0f0c1fc82f9075a1cc4bad878c830701cc0af826d000a0694370803282bf057c19981492731057e0dd808d02be04440c1415f82be01cc2cb803d00f603140bc80a50352354a0bcc597172e354c0bc8a34835306a4b728a35172d06a65b590bd186505e61f2822482bf01cc0dd81a9031a1bdc015803d02be0a24046810d039220341c78111030616c42a2855d00664e7c2be83310cea11f40fc81a302ca0b3c1858179063642ca0c1c07306e6060a0d4c08d011e00f49db8333035243620e4c0730b560444052808d007a057c0e480df0307060c01441c980e604442d28597007a01ec1b980c503920e8419b817b03ca2e6c6918d572dca5d7a0e4c1c918222094b7283b68393342c5b68e59193106ee11086e1182605b491b832a8373033439b41b18222067a0d0c82916d9064e0c580690cbe0b340ba418b80d215f406f848f030704c4102417580e6010406f81110a6e058401481830f01059e2a3842c829f03e400685b104be2b140a6c0db0bc903be35981a30bd2126c3ba85a1158903ae1c384590666036e0f5897a8087010cb9b80da8143019c075404d9e723b141af8ee0807b0e2c01e825f06e60444050804d04b609440028301005225ac14f8131011a0812026c0a1007a04441b9808b0b561fbc48b80a50eb610f402683990f1501362d1817d018a04446918b6d0682013464c81db07d6220c442887710da07240d880ad00f6009409a40a1807a097c050800501b1028601e811106e6002c0398597014203bc0a680c904ea)))) (q (q (ReplayFast.packedGroup 6 0x7f400082831eca0014028803d00be0eac1d6951707ee01cc032877f0f024a2c96b868d12ae075c99182ae80cb000402f83ab2a2e014401e930724521cdc1da8165010622b202fc00105063d94028803d00be0fdc03284d124521df43a4873680e70ad41908395154e1a3c3c0406580260ad42ec8321072a42da02fc001000a1cac02c90e31dda13cc0418a9680a3000401e828303f20b5409284b9000a014402f8237283600b40fe8059002600c44748eed21b2075c3198af080bf000414184b9024a1d14000805e80a3000414184b9024a014402fc1fd0efe015e016803080a31cfc3a2816f075900f60008096806f00049a4402d80023da2010c0471101007e27284aa803300040fe400d850253d2000c01f018a00dc0398111003200b4028814900ae00042bd87491bb5000601b80730292290403c8021001a174c8f092b1007a00042cb80df01562ab4a8a8121080200540a5805f0ac20194b5a80e30b810196109897705be02d202fc03d0b2e017cb5a8c7a80bf2e8404e8b2a80af01cc01b80512562052401680190362015c06f896b019202ac556824302fa158402f405780e600dc02892b1005a0064142846300ae00ac0018a2f0c2a0194074821e80cb00047124057806e118c039857b050a1574016801900a24ac40b28021001a27e40a4823f0b2e1f342bb8b03026a1264250877d130a02b439486f7042e2afcb39814b0f2a239469084d906fa17c405884c080a300b400c8073047e00dc00080510b5606c40eb877f0f0204d435c86f72e7200ac067817d01920a145818001006e01ccb9c80cf0fe603cc6c887790c2a0832028c073047e00dc03c80510ae215ec9fe83cd011101460008073007a24ac016823f006e00844b5805109ce4aec3a781352e6635dc2c782c680a301cc01b896b0fe2000401e892b00f252e432a89470d7a0b1c0de80a2805b0064039823f006e00840008079005a037c4b580510b9a0a6c14e85e923d257d404a402d803201cc11f8037000201e401680570b56075c3bf8781026a1ae437b84c900c700ac1f1405780e600dc2b880010fe206b2016c051003301cc11f8001003200b438a8fb4805b00643f78073006e00b403a877d0dee00ac02b81ed1559015e0398037003200b4958803d00421b5411b8075014a000409a808d07220a2c4b583731c12016c2408ead09ea01cc01b8019005a4ac401e80210daa08dc0528135072201d4046828b05525ccc9108e090002016c2408f0f101e25ac1b9877d0dee00ac3f78079047e195c0f585e5015a12643d085972dca023c16c805705e9016e7808ff10336410202bc48106fa12b45c483b9195900b600081d700c500660398037029200b409b8018805b00b437b802b0fde01cc11f803700021c6c22c91e903d604bc50f8064805b01cc01b81490fde08fc088802d078a015c2d888410031015e01b814900023ee409b40518002081a010c073003e08fc06280210dc203e4002803725621acc2bd86df25821a0c3448dbf00a21cdc520956b06ce47841d5805680a301cc01086e10d661b7c341877d0d1203e42b8801f047e004c3a684dd04c653a44ed8576806f007c0008050804b361c6c7847f1b29008603980f9000208fc00f8169003a00f449583ab246e00840eb877f0f0204d435c86f70f8e08dc0158737006e2c0a010c073003e000407c803d12560eac91b80050b560064066814280030094010800100e6059c08680bf09050096012805b000201cc0b3802515123d8c117800480430094ab88001240e00940398077000a03e40108a57234209ea03bc7f100ee02fe000802500f201cc37b906b005614dc0ff40778002481c039802500ee0a14061829b12d60444014407780e600040b380250b6211349fa844f14ae194c3278135000e08c491b931113d647ca010c0730002059c002906b0c82295c02e81df085d000603c800100ee00940398111018a007c0108029050a4f9405f82d7031a0b9402384cd09760bac1e983c512f2077c1a785a6817f01cc1428025003e07ac54c818500fa49ac094819b2c761e72010c0730002009403c877f126a1e0406d82d68003009403c85dd0fe21fbc1ed8001004203342d5810b003e032c14d407982c201ca03bc07300f214dc16b828512d6151c05f81a3004a073c00f81df026a03442668095079a01dc0d34079817e009403985b127ca15ec2b882d7034a033407d829b00f209f422c40fb828609345ff40bf804a01cc05f85b10ae20b5c3c040bf8b9a009607d80bf0d0e01cc00286d50e460a14081853702c24d5c01282d7003e04442cf93830f2e40d47f3819b1de1009607d80bf0d0e01cc00286d50e4614dc0b0825f004a03fc08381352e760b442f2920709c24c7a083c0d12e3503fe9d682930ab5009607d80bf004a01cc1428103000a007c3be8107025e139c07f8291007a435a083c0fb017e01cc3be854703be4c5403980bf000a03ec14280ab02c21a1c36a8723003e04d429b84cd254a1f9c0d8884f0191009607d9315017e03ec03982850efa02ac2258687020e090439681610a8e077c00f80050daa1c8c01292a512f620bc03980c5168e0a142cb838b074e48043df80c9036205f419481b31851041e07d80bf00e60a143be80ab0a8e058400f8687000a1b54391853726ae009409a84cd07a60f141a782910ced) (q (ReplayFast.packedGroup 6 0x348a006c00103ee0ed41b482830002002458e81f703f609441da85b12ad62c7c006826906fa0054141800103f6094400485b103ee414495487bf0af6073403540158afe4aa2004c001002a18a4142800b0472165c00481f7007e4aa4a8b87bf00620594ab886c506c60ddc488891311de21cc00d81b509f206ba018c0010506005431481bf0466491c1378031122e1af413f403f80020a0c00a8629050a08e400481f7037e0014136803f0466491c13782d5020a00c448b89cf0e8a07c4b85827f027a0964067817f02fa01cc79880f51e6901ce00087b8807f000400a8629050a002c11c800903ee00fc03984e304923c82039c001049228140cf403f800200543148285047200240fb803f2e7209240cf86f5081900fe00286d50d721dfa00ac2830c520a140df87db04161dfa004c373050607ec128800106a200243f887ef07690026000835103ee002401f8015076a00041b4401580020d44004803f00e60054ab883b4802b0a0c0008b1d164207dc0fd81bf000a167c0a792b10f9a128426e82b9002a0ed4178816303a606bc57283a7113501ce000807302420ed2039c001076a1d2495487770d7a0e2201fc00100f607dc0df8981248e0b540828031139e152cb85963306b209640cd80ce80130a0c03d81bf001208cc4c092470062245c13f400980020d440fb81bf04e600fc0048007076a290408c8276807f00041a88b2100f607dc1da95172552065457282bb08a200fa038c3830bd207ac323406b807e15fc1f34065800219ea030c0010b75017e4128ccc80ab000433d80551a8a2e5c62792f110f6218c00083e106a204aa02ac0010cf61c9c1f0835100aa31045bf83ef166a05440a9863719490156000872706a2038402a8b4700be148449781510631017e83582fb18890166000867b0b2e0f841a8805918822dfc1f78a35166a34ec0a88917194901661a8859700aa2d1c2fc83b9125e054c18c40558002165c1a890b9094a038427f875f0dfa3e74393807f0cf20154286885f10c221dc45388f510da4bc416084bd036e06d410d843b06fa052c5c48917050a2d6c5c6803307d222ac0be86f508ce51c45b08b33009e00445158b4e80ab1bf427f850d10be21dc47a92f1097a0df45c4891706722db2021c00100d500f619d8ca4804301540218021007a00ac6c586f708e617a40c38d94807b0e1c0d184590fe608d401e86af01360cca010c04300420bb400fc49b050613ac0378113022a001c28c851b0bbe1774254803d2dfa4b9c09f807d05d6000402e96fd070e1cb424d828309d6039c0ef801f03fa1fe409494fd1a423214628819d138100f601e8386804314641c38021007b0074357803c8043000428d851900b217740d1849b0bbe0e1c14184eb0042135c71e890d0952153432380eb0ea604a4a1281f701fa14043ce4059870e126c14184eb0346062419a86af0d0e008402c404380860bb202cc1d5271e135a021cd911b1e010c24d81a30af216c2021c04300ab16c417640439b22363c22c80430ae60bb2021cd911b1e126c0d180430aee0bb2021cf391b22363c22c85190506126c0d18ad71d8a0334acb84eb1e42117c47388a300c23b8403886bb007a008471e8054807b126c2e3801d0c8e1832009c00106ea126c0d1828308c60d4428080132766363c6c894a504a1004e18983750d72126c0d184d71c7a1bdc50f8723005614641c1400d80022c240bd8aea800b00040098a41000a03340928736800b004c3a6800d000a27748f240058002004c0069577021e045401e81fd00260aac16a8043000a1d340fd832f00720eac4cd89d72b72369c3be8345006d00f69d08012801b004c3a6877f00261d3400684ed0d660192006c0010086004c08b8073022a043c520800d007a0ed2006c001005a004c08b81fd008601cc08a810f000a1d341d583ad082e0c244eb83f700be00341a792d70ef900f600081fd007a016417e830913ae0fdc02f92c3047900f601e801314821cdc0418eec80e7000402b81fc80bf07ec101404380020a0c7b280130e9a045c1794013802637ec00080430026094c0b5805f05aa0ed202fc0010086004c0f38af100022c4c5718b1f2dca1c5a021c01303ce094c02f84b9000a000416a80970086021c066808101c23a5a021c001012e2cfc5ef8c0b06a202dc0a98e9700863aaa02fc05f037237ec009405f802637ec000801303ce1cdc041805f2b020924779405f8002004c0f38165002e1cdc04187c280a32e640a98d54806f3b8c3954017817220a45a6401380020a0c02f80130346126c38c8fb5272630e43c08745260d004e03a874900a21cdc01b80750e9201cc028803d002e544c03b8079002501de0008dc12e7a4ad4131938907620ed40418076802f000403a874900a200f40468249002d023601b807300f31a2436f40378002017c0fe83fb00ea1d24028803d006e1cdc3c090b7038a51043e3833d064100de000805f03fa0fec01b8005007a37041d1801c80ef3af477885651dfd01d602f80730efe1b7c389877c80e700f43a2877f00020a0c35886b309d213b405385db284a0e6c9c180f90669017e028805f0e8a196c3bf877d0476191c105406587521dfa02fc05f019a2e74028805f019a01940398bdf17c6305c07682a510420d7460c951717e901ce0668bfa80cb0004578405f8002) (ReplayFast.packedGroup 6 0xee05488c080630a0c000800903fa07a403580730e46003411f802d002a1df4270814c802b000400883730016001c00481fd0eea039400a81a1076a059412480b906a23e441328f20802b0a0c000800903fa1dd4072801106e6002c03580730e46001c006823f005a001416a865701c2145403f85e5002a0a5400b8af7163a2b8c13380bd1f22120474e401786a23bc200ac00100220dcc3f1800905aa038403582370016001c00680f1002a0ba433d83511d390056222854905c500460358073000e003411f80090b620104000800300e600240fe800d0b6209142ae801b024a0004003806b000601cc00481fd001a16c4122855d003608dc71883a7155e13b43ba82d5000a2a2407082e305260562003c2830002003411f800903fa00b4001803100e601ac9588dfb13f206f40f983bf0832001c2d8855d00360b5411b95370985001e000800d047e00c403989f9005a01ac0de800903fa0dcc4b1909d0022001c00b8123002a03747a6403180020a0c006823f001207f401680050efe1e0435c84e72e722b9c0f983cf0832107419888912e1e0a6c14f8b030d1e0e9c2cc85b0801b0a0c00184b904a20bbc12f8a89008600343bf80c10d721bd42ae8030801b0a0c000804309720bbc0b2825104be00240fe80031bf6068400d83b50aba0d4405c803b213a0032021c28304a2097c1778a890ba900de14180010972165c0048003163e2c4c5718285122e091c0058053160a23c40f185b705650056141850a80130a0c00081f7005a3d94004898100ae00543bf400980020a0c00481f71eca16c42ae8003006300fc00d4015801216c40fd87ef1606005200dc4d91a15005e14184b90b621fbc0fc803f2e4206f40f9885d077e1f8c03f81ee801b00041248e9e800700c400d801700d600dc11f800309360a0c2e386f700c5000e01b823f0062000c00b806b00e60034021804f008300040168040809f000401880030036005c035800d03fa38c40278237074e2abc171404f8002006c01f800d02ca048c124837d06a23c4a021c001007e00dc0018017001a001403d82950526099402184ed0eea000416880310036005c035800d03fa05647188087035e2abc11b808c8087000411f80310006005c0358073001a019c57a804183fa009c2708074806f0004001801b002e003400282ed066a0a4c13282270b1200fc08484771cc2020a018c2830002000c00d801700e6003429080050b62002c25c82ed066a0ec415f8295052609942958177006e0192001c01b0a42000c2d8803f05da01c2001c01b006200fc03880010062003400180e11c2a0b54056803f044e115c00b806b00e61c8c362823f0aee2c0c24c877d02ca1bdc2f8837d098223dc47682490921000e018803f003601c400080310082003429082bf002e1b1408f815302aa001414a8463000601ac0398723047e15dc581877d16b601ac0398005046e36b4b0240418002005c035800d0a42010c04c823700823d340914041802e01ac290800d00860264231800300e61c8c0f6801700d608dc018803f00360102021c031007e006c021857d00e1010e000803108c6000c00d801700d601cc391800d000a034c91081ed1e9a018458e804f2dae0df4148828704521b741c2805b1faa402c7a9835b00850186000803108c6000c113801b002e01ac03987231e9a2c741be830d047e529458184a3130a2afc01140318506000400d801708c62bd4077401b80020a0c00b806b0a4248acb7596fd0346001c030801b08ce126c9c9861107c5006e1418001002e148491596eb00c201ac039872305de184407540178002006c00685210062005c31385e90e320c1200bc521003600c40198001001a006c132808f002e01b43bf800302d9005e000801b001a0994290803102ca0df40008165007e048c12480171f11023e00d8521006200fc038407585061c8cb4f897a80e30a0c25c804182ca01c42fe40318506000452b8dbd00824d04952401b8efe006c29080310f0101c6141800105de0c1a018c2830dee00ac038807502b600c4128407181820074079823f160616c200dc77f0506006c29080710f022a2401882ee80e314840ad878080630a0c2d8823f27ca0014a27906b000e09f4bb083e28037030411f85210b62006c00e84dd0efd006e00e80c100363a2c74485768037006c2bb8d8f090e398a00dcd91090e3992006c2830a4207ec0df800d0fde260425c85b100ae0054581877e802b0a0c00084b91302015c923946f0d1616c416a83ff03f60fb4549811d26825a64811825d041d003601f800d07f6559c00d400d802a00341a88c35011a0a0c00a800d06a214840fd82510b6206fc0028031024e1cac54f8e431dfa494c038408d800214842968a89049202ec1be822a810f13540a0408389aa0d5a040c1a3070501fe32d821880fb068c1b2407983f2266203bc1f9141501d612f920880e71b5c002406b8daa0012030c7192cce001201fc749255200041418dfb1eca018400485b10af613b4a8a83bf06d20e8c8cd80050fa20ae452080a1014d00561138015001a0d44018803f2ace309c08d94df08520554ae688cc807f0004004816504920df454490e880630a0c0fd800904a216c41fb81bf0036547c24d81472dba01c43f9864680370004004816504920e8c1be90e8802b07dc0cf8415080e))) (q (ReplayFast.packedGroup 6 0x16c01a88330111004600580010006003c0fb800520d6029c0b2808f0152032491b80bf06fa02940bd9050801f02bc02b808c80070004002906b0032003c0018027016e0072001c00f001200040058003003201e401687ef0132029c002857d181e15ec23081ed04d638c402680da801f0024000800b0006006403c800520d6029c055800f1eea01d4048882500763522004c099014e01fa000c00b000a00040df81f728de007c0648097246e031400480a5017e029c0bd819701090006005823f002a001400980170132008c01480ab0002003c008816500ee17cc01e80588023003c05380050546159c0088b89195200ec2f98f891f3a1be450b4011800a159c1be80b522be2d6c37c85f300a1003e002800f003602d40084029814e001402e8f130052003c1be801a80531d8c3b68f35016e3cc2011c099014e001452b8837245601747598f310eda034200bc49b0bd24e4c1ba94a5008e303c1b04013802a002c3f785e10aa202645588017002617a4018889f00e258a200bc0a7005e01946da4015812e002c11f8005002a008c01480a70132005a014c49b0bd24e4c0398047123a0062011c23f037e07dc00f83a500c2018c06280090ff9005e005823f000a005c03b81df0be600b4049842d296a0e940578032802f002c0478019001a01fa00ac01523c639dc00b401fa8de023a00ac00b0aea01bc0278023002a029c04c802900de08fc0f483970946007a014ca5d1b21008e08b91e3002f023ca378018802b025c040400b81720bb4053800501b207e40fd81650016030483593f500ba1d5c01d83110021002e17680d903f205940fd800b08c6029c0028a5726620c5c01d85fd1711002e17680050312295c130400586e6097c002849b05da002c04b802d072e01b428f8bfd0a2e189c00a80b70066278c4b58a1f0d1e0a6a00ac627070e0c4c10589e312d6027c0508023008a0a6a002c00523c6023c48b8053002e00a404583d10f160052014d1e3011e245c00b81f7012202642d183e50052025402f40298146034a00bc029011607dc04c80168053326467f8d23014e105402a8039186a0264709803f205e00a202acd23082a1b245b640378b8600da002c099014e001402a801900fe01e448b8017012201ac014803b0c1e003a00bc01716da348c67f81db019901ae43188cf10be21dc048806b07ca29cc01e842881233044008407f8122059401d80ad1a4202ec0184055813207dc02a8ef3018640da02ac05302fa0d8c0458215019100160298099014e097c06c8ef300fe3dd403281f7020a032406186a480070014001805480b3000c02c80048027004c00240db80060512048c0030121034e001810081a3000c3ce40cd86320012065c28302b9032600182ce818b000c180408b8006022a000c001057d030e00084e2817f00041eb40bd8006052205dc71d000902e6001860281130a0c04440b780060cca05ac2fb000902c6000811c815f000c30640ad881e0012055c00104c902a600184b4814f000c1588004814b000c25b40a380061d6a04ec0010609021600180848137000c0f0409986a2001204bc00302190256598800481270004057408f800616aa046c0031ab5021e00182830dd5020e000897e80ff0004b4c407b85064e3a03acb4d000901ce1418ad680a700040294071800236f2036c2831bfd01aea9a800480c70004a1240618002562a02dc283138d013e0008af480870004049404181da001201fc0bb000900ee05c8004806f000c6414031800635c2017c00101c100a60958004803f000408c401b8006354a00bc0031a3900560018cb88023000c5cb400f80063512003c1bf000d002e141816a800b00045898003000203f4000800f163e002c48b8b0500222bac00283ff07ba107c57d82db16110016000801115d6002c0078b1f122e2c140028b1d15c605c48f186f715f642d457b8abb042a2c840ec8b088023000c000800b001e2c7c48b8005163a2c9403c837915ee2b8c37e82470275003e00180010016003c59480050a42478c57d8405064616c491b8a9b161206bc5458ae306f251bc0f08aeb0e1a0b6c0b78b04801f000c00082c48017000c000860a800f46dc01c400585da000c00080fd05060004001800509361fc4003802d00fa002407c822d03d6274c1aa862718720ccc3aa8a1500521bd43478638800f1fc400282850015001624d81a30382001c3f88005001a5292002c0030002001c00285b1001e182a006c0030841002e0168009800216c424d81a300fa15dca528519045a2434ac5801f2511001e001800101f900160008b1280070044003803300221e0400187151ec60034002838102ce2d0c11740038002001c006800903fa00b40018017003616c413980010022001c001800903fa005c00d8033001600540b2835109f25b4c790401b8aba0dcc122801a802f000400a80110f02001c004868d0e221c4c00e826502ca42e427c802e802b000400481228023001c006802d00e601ac39180eb002a00c400883730016001c0048165002e0d4427c8f20802f00040914015806200441b9800b000e003401680a900761df400b801502e600da018c0310022001c006802d007e02a4276403f800200441b9800b000e0024016803f04e6048c0d0824904ca059405c8f90806301ac0398723000e003401680eb0061) (q (ReplayFast.packedGroup 3 0x4992000c00b000a00040018007017a02dc1c340078dee003c04b802b0c4e126c0d194a50aee001c050801d01ae010a007c49b0a8a513c267804b002200b40074011a7ca17741b780cb01320122007c5450936068c2bb80990041001e24d81a30c4e001c04e801d0aee026401240078c4e126c0d18073037e031c05094a4800700040058005014e41ac04c800303f606fc0fb8097001e00441ff92470d16004c045801502e605ec06d8017010607b475280870082001c01b8c64802f07ec00e807b0162019c0598562802b0ffc0fd8015003a035403480b0802b15f404180ce802707ec00781bf246e026c54d870d02de) (ReplayFast.packedGroup 1 0x1400081990002001400181fb01ed000e00c808f000a002470381c105da003403e8ae70f1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37870 : (runProg 6 (evenMask 217) (s37870,get4 s37870 0) p37870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h80 h88 h96 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37870 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3204,(R Z7249 u104 104),(R u1 Z7 1)⟩,⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z4332 u100 100),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1553,(R (R (R Z5379 u60 60) u100 100) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6358,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u12 Z152 12),Z3460,(R (R (R Z7504 u24 24) u88 88) u104 104),(R u12 Z152 12)⟩,⟨Z1009,(R (R Z4611 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1831,Z5580,Z1831,Z1831⟩,⟨(R u49 Z2532 49),Z6584,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z332,Z3696,(R (R (R Z7660 u24 24) u88 88) u104 104),Z332⟩,⟨(R u29 Z1255 29),Z4829,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2049,(R Z5723 u96 96),Z2049,Z2049⟩,⟨Z2754,Z6829,Z2754,Z2754⟩⟩,⟨⟨Z531,(R Z4012 u100 100),Z7782,Z531⟩,⟨Z1408,Z5163,Z1408,Z1408⟩,⟨Z2229,(R (R Z5982 u24 24) u88 88),Z2229,Z2229⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6985,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3268 64),(R (R Z7308 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z906,Z4422,Z906,Z906⟩,⟨(R u93 Z1595 93),Z5436,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6450 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3505,Z7533,(R u65 Z226 65)⟩,⟨(R Z1041 u88 88),Z4692,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5618,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2579 49),Z6726,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z3759,Z7688,Z360⟩,⟨Z1316,(R (R Z4891 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2136,(R (R (R Z5750 u60 60) u96 96) u124 124),Z2136,Z2136⟩,⟨Z2781,(R Z6848 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z573 12),Z4139,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1441,(R Z5224 u96 96),Z1441,Z1441⟩,⟨(R u12 Z2249 12),Z6032,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2970 u60 60),Z7017,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,Z7343,(R u65 Z65 65)⟩,⟨Z934,(R Z4519 u96 96),Z934,Z934⟩,⟨Z1733,(R (R Z5478 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2490 49),(R (R Z6482 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z276,Z3591,Z7592,Z276⟩,⟨(R Z1118 u24 24),Z4716,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1949,(R (R Z5653 u96 96) u100 100),Z1949,Z1949⟩,⟨(R u113 Z2617 113),Z6769,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R Z7706 u104 104),(R u65 Z441 65)⟩,⟨Z1349,Z5093,Z1349,Z1349⟩,⟨Z2173,(R (R Z5808 u60 60) u124 124),Z2173,Z2173⟩,⟨Z2817,Z6869,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4187,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5271 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),(R Z6138 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3011,(R (R Z7107 u24 24) u88 88),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3394,(R Z7371 u104 104),(R u1 Z102 1)⟩,⟨Z982,(R Z4556 u100 100),Z982,Z982⟩,⟨(R u103 Z1808 103),(R Z5537 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2515 113),Z6536,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z297,Z3644,(R (R Z7639 u24 24) u88 88),Z297⟩,⟨(R Z1170 u24 24),Z4761,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2019 103),Z5694,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2679 u100 100) u124 124),(R Z6810 u104 104),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨Z503,Z3874,(R Z7744 u104 104),Z503⟩,⟨Z1381,(R (R Z5135 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2198,Z5858,Z2198,Z2198⟩,⟨Z2841,Z6948,Z2841,Z2841⟩⟩,⟨⟨(R Z745 u16 16),Z4251,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),Z5325,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z6244,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3047 u124 124),Z7217,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3208 u128 128),Z7253,(R u65 Z20 65)⟩,⟨Z830,Z4351,Z830,Z830⟩,⟨(R u29 Z1557 29),Z5399,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u12 Z161 12),Z3465,(R (R Z7508 u24 24) u88 88),(R u12 Z161 12)⟩,⟨Z1023,Z4619,Z1023,Z1023⟩,⟨Z1835,(R Z5587 u96 96),Z1835,Z1835⟩,⟨(R u113 Z2552 113),(R Z6606 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3715,(R (R (R Z7664 u24 24) u88 88) u104 104),(R u103 Z336 103)⟩,⟨(R u93 Z1281 93),(R (R Z4846 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2055 u39 39),(R Z5734 u96 96),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2764,Z6833,Z2764,Z2764⟩⟩,⟨⟨Z555,Z4035,(R Z7800 u104 104),Z555⟩,⟨Z1412,(R (R Z5175 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2235,Z5992,Z2235,Z2235⟩,⟨(R u113 Z2921 113),(R Z6993 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3278 64),Z7316,(R u1 Z37 1)⟩,⟨Z921,Z4451,Z921,Z921⟩,⟨(R (R Z1627 u16 16) u24 24),Z5442,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2420 109),(R (R Z6458 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3530,Z7552,(R u65 Z239 65)⟩,⟨(R u29 Z1051 29),(R (R Z4698 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1928,(R (R Z5635 u60 60) u124 124),Z1928,Z1928⟩,⟨(R u49 Z2589 49),Z6748,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3763,Z7692,(R (R Z378 u16 16) u24 24)⟩,⟨Z1327,(R (R Z4902 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2151,(R (R (R Z5758 u60 60) u100 100) u124 124),Z2151,Z2151⟩,⟨Z2785,Z6852,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z580 12),(R Z4151 u100 100),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5240,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u12 Z2257 12),(R (R Z6054 u24 24) u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2982,(R (R Z7056 u24 24) u88 88),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,Z7347,(R u65 Z69 65)⟩,⟨Z959,(R Z4539 u96 96),Z959,Z959⟩,⟨Z1755,(R (R Z5496 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z6494,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z285,Z3614,(R Z7607 u104 104),Z285⟩,⟨Z1131,(R (R Z4721 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1960,(R Z5658 u96 96),Z1960,Z1960⟩,⟨(R Z2649 u60 60),Z6773,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z455,Z3847,Z7715,Z455⟩,⟨Z1355,Z5100,Z1355,Z1355⟩,⟨Z2177,(R (R Z5815 u60 60) u124 124),Z2177,Z2177⟩,⟨(R u103 Z2821 103),Z6875,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4211 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1489 93),Z5292,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6184,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3021 u60 60),Z7121,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3432,(R (R Z7489 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z986,(R Z4575 u100 100),Z986,Z986⟩,⟨Z1819,(R Z5542 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2519 113),Z6543,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z303,Z3652,(R (R (R Z7644 u24 24) u88 88) u104 104),Z303⟩,⟨Z1186,Z4779,Z1186,Z1186⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5699 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u49 Z2700 49),Z6814,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3880,Z7749,(R Z507 u76 76)⟩,⟨Z1390,(R Z5142 u96 96),Z1390,Z1390⟩,⟨Z2211,Z5862,Z2211,Z2211⟩,⟨Z2846,Z6955,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z755 80),Z4262,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1505 29),Z5345,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z6252,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3051,(R (R (R Z7230 u24 24) u88 88) u104 104),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3237,Z7259,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4364,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),Z5411,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z6416,Z2382,Z2382⟩⟩,⟨⟨(R Z188 u76 76),Z3491,Z7513,(R Z188 u76 76)⟩,⟨Z1030,(R (R Z4663 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1839,(R (R Z5598 u96 96) u100 100),Z1839,Z1839⟩,⟨(R u113 Z2556 113),Z6632,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z3721,(R (R Z7669 u24 24) u88 88),Z343⟩,⟨(R u93 Z1293 93),(R Z4855 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2096 45),(R Z5739 u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2772,Z6839,Z2772,Z2772⟩⟩,⟨⟨(R Z559 u76 76),Z4043,(R Z7808 u104 104),(R Z559 u76 76)⟩,⟨Z1418,Z5182,Z1418,Z1418⟩,⟨Z2239,(R Z6000 u104 104),Z2239,Z2239⟩,⟨(R u113 Z2934 113),(R Z7001 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 (R Z3290 u60 60) 64),(R (R Z7332 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z925,(R Z4471 u96 96),Z925,Z925⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5458 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2424 109),(R (R Z6466 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z251,Z3555,(R (R Z7569 u24 24) u88 88),Z251⟩,⟨(R u93 Z1082 93),Z4704,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z5642,Z1937,Z1937⟩,⟨(R u113 Z2603 113),Z6755,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3794,(R Z7697 u104 104),(R u80 Z384 80)⟩,⟨Z1337,Z5068,Z1337,Z1337⟩,⟨Z2159,(R (R (R Z5780 u60 60) u100 100) u124 124),Z2159,Z2159⟩,⟨Z2802,(R Z6857 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4162,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1470 29),Z5249,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6068,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z2992,Z7085,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z88,Z3357,(R Z7354 u104 104),Z88⟩,⟨Z968,(R (R (R Z4543 u60 60) u96 96) u124 124),Z968,Z968⟩,⟨(R Z1761 u100 100),(R (R Z5506 u60 60) u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2507 113),(R Z6504 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z289,Z3618,Z7619,Z289⟩,⟨(R Z1144 u88 88),(R (R Z4726 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1971 u104 104),Z5674,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2653 u60 60),Z6799,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u12 Z471 12),Z3853,Z7734,(R u12 Z471 12)⟩,⟨Z1359,(R Z5116 u96 96),Z1359,Z1359⟩,⟨Z2183,Z5846,Z2183,Z2183⟩,⟨Z2828,Z6906,Z2828,Z2828⟩⟩,⟨⟨Z696,Z4227,Z696,Z696⟩,⟨(R u93 Z1493 93),Z5302,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6192,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3037,(R (R Z7176 u24 24) u88 88),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,Z7494,(R u65 Z126 65)⟩,⟨Z992,(R Z4583 u100 100),Z992,Z992⟩,⟨Z1823,Z5558,Z1823,Z1823⟩,⟨(R u49 Z2524 49),Z6552,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z317,Z3658,(R (R Z7648 u24 24) u88 88),Z317⟩,⟨Z1193,(R (R Z4796 u60 60) u124 124),Z1193,Z1193⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5706 u60 60) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3923,Z7757,(R Z511 u76 76)⟩,⟨Z1395,(R Z5147 u96 96),Z1395,Z1395⟩,⟨Z2217,(R (R Z5869 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u64 Z2854 64),(R (R Z6972 u24 24) u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 Z760 80),Z4278,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1509 29),Z5358,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),(R Z6264 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7238,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3261 u128 128),(R Z7267 u104 104),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4384 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2394 45),Z6434,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3498,Z7525,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1037 u88 88),(R (R Z4682 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1871,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1871,Z1871⟩,⟨Z2575,Z6720,Z2575,Z2575⟩⟩,⟨⟨Z347,Z3737,(R (R Z7676 u24 24) u88 88),Z347⟩,⟨Z1309,(R Z4862 u100 100),Z1309,Z1309⟩,⟨(R u109 Z2121 109),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2776,Z6843,Z2776,Z2776⟩⟩,⟨⟨(R Z563 u76 76),Z4126,Z7834,(R Z563 u76 76)⟩,⟨(R u12 Z1425 12),(R (R Z5190 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2243,Z6012,Z2243,Z2243⟩,⟨Z2956,(R Z7009 u104 104),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3321,(R (R Z7336 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z930,(R (R Z4503 u60 60) u124 124),Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5464 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2457 u16 16),(R (R Z6474 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z262,Z3572,(R (R Z7576 u24 24) u88 88),Z262⟩,⟨Z1101,(R (R Z4710 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1945,(R (R Z5647 u60 60) u124 124),Z1945,Z1945⟩,⟨(R u113 Z2613 113),Z6759,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3800,Z7701,(R u1 Z408 1)⟩,⟨Z1345,Z5079,Z1345,Z1345⟩,⟨Z2165,Z5797,Z2165,Z2165⟩,⟨(R Z2811 u39 39),(R Z6861 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4178 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1476 29),(R Z5262 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2298 45),Z6096,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2996 u124 124),Z7091,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,(R Z7362 u104 104),(R u1 Z92 1)⟩,⟨Z972,(R Z4550 u96 96),Z972,Z972⟩,⟨(R Z1786 u39 39),(R (R Z5529 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2511 113),Z6516,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3633,(R (R (R Z7635 u24 24) u88 88) u104 104),Z293⟩,⟨Z1148,Z4732,Z1148,Z1148⟩,⟨Z1975,Z5679,Z1975,Z1975⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z6806 u24 24) u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z491,Z3861,Z7739,Z491⟩,⟨Z1369,Z5121,Z1369,Z1369⟩,⟨Z2187,(R (R Z5854 u60 60) u124 124),Z2187,Z2187⟩,⟨(R u103 Z2832 103),Z6921,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4243 u60 60) u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1497 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6208,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3043,Z7181,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3454,Z7499,(R u65 Z130 65)⟩,⟨Z999,Z4601,Z999,Z999⟩,⟨Z1827,Z5572,Z1827,Z1827⟩,⟨(R u49 Z2528 49),(R Z6572 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3675,(R (R Z7653 u24 24) u88 88),(R Z325 u39 39)⟩,⟨(R Z1198 u88 88),(R Z4815 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2043,(R Z5718 u96 96),Z2043,Z2043⟩,⟨Z2748,(R (R Z6824 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z517 12),Z3998,(R Z7773 u104 104),(R u12 Z517 12)⟩,⟨Z1402,Z5158,Z1402,Z1402⟩,⟨Z2222,Z5958,Z2222,Z2222⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6979 u24 24) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z812 80),Z4310,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1533 93),(R Z5369 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z6288,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3169 64),Z7242,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3205 u128 128),Z7250,(R u1 Z8 1)⟩,⟨(R (R u80 Z827 80) u96 96),Z4334,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨(R u29 Z1554 29),Z5383,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z6360,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u12 Z158 12),Z3462,(R (R Z7505 u24 24) u88 88),(R u12 Z158 12)⟩,⟨Z1017,(R (R Z4612 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1832,(R (R Z5581 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2549 113),Z6592,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3707,(R (R (R Z7661 u24 24) u88 88) u104 104),(R u103 Z333 103)⟩,⟨(R u29 Z1260 29),Z4831,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2050,(R Z5724 u96 96),Z2050,Z2050⟩,⟨Z2757,Z6830,Z2757,Z2757⟩⟩,⟨⟨Z550,Z4023,Z7784,Z550⟩,⟨Z1409,Z5164,Z1409,Z1409⟩,⟨Z2230,(R (R Z5984 u24 24) u88 88),Z2230,Z2230⟩,⟨Z2893,Z6987,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3272 64),Z7310,(R u65 Z34 65)⟩,⟨Z907,(R Z4426 u96 96),Z907,Z907⟩,⟨(R Z1604 u96 96),Z5437,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u109 Z2411 109),(R (R Z6452 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3506,Z7534,(R u65 Z227 65)⟩,⟨Z1042,Z4694,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5620,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2586 49),(R (R Z6736 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z366,Z3760,(R Z7689 u104 104),Z366⟩,⟨Z1321,(R (R Z4895 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2139,(R (R (R Z5751 u60 60) u96 96) u124 124),Z2139,Z2139⟩,⟨Z2782,Z6849,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z574 12),(R Z4146 u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5229,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u12 Z2251 12),Z6036,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2972 u60 60),Z7039,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3333,Z7344,(R u65 Z66 65)⟩,⟨Z936,(R Z4527 u96 96),Z936,Z936⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨(R u49 Z2491 49),(R (R Z6484 u24 24) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z277,Z3594,Z7595,Z277⟩,⟨(R Z1119 u24 24),Z4718,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1950,(R Z5654 u96 96),Z1950,Z1950⟩,⟨Z2626,Z6770,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z446 65),Z3824,(R Z7707 u104 104),(R u65 Z446 65)⟩,⟨Z1352,Z5096,Z1352,Z1352⟩,⟨Z2174,Z5810,Z2174,Z2174⟩,⟨Z2818,Z6871,Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4198,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),(R (R (R Z5274 u60 60) u100 100) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2304 45),(R Z6140 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3017,(R (R Z7108 u24 24) u88 88),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3395,(R Z7372 u104 104),(R u1 Z103 1)⟩,⟨Z983,(R Z4563 u100 100),Z983,Z983⟩,⟨(R u103 Z1809 103),(R Z5538 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2516 113),(R Z6538 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z298,Z3645,(R (R Z7640 u24 24) u88 88),Z298⟩,⟨(R Z1171 u24 24),(R (R Z4765 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2020 103),(R (R Z5695 u60 60) u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R Z2680 u100 100) u124 124),Z6811,(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨Z504,Z3875,(R Z7745 u104 104),Z504⟩,⟨Z1382,(R (R Z5138 u96 96) u100 100),Z1382,Z1382⟩,⟨Z2199,Z5859,Z2199,Z2199⟩,⟨(R u64 Z2842 64),Z6949,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4252,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5337 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R (R Z6246 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3048 u124 124),(R (R Z7227 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3209,Z7255,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4356,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6408,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z164,Z3467,(R (R Z7509 u24 24) u88 88),Z164⟩,⟨Z1024,Z4658,Z1024,Z1024⟩,⟨Z1836,Z5589,Z1836,Z1836⟩,⟨(R u113 Z2553 113),(R Z6608 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z340,Z3716,(R (R (R Z7665 u24 24) u88 88) u104 104),Z340⟩,⟨(R u93 Z1286 93),(R (R Z4849 u96 96) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,(R (R (R Z5735 u60 60) u96 96) u124 124),Z2083,Z2083⟩,⟨Z2768,Z6835,Z2768,Z2768⟩⟩,⟨⟨Z556,(R (R Z4038 u60 60) u124 124),(R Z7803 u104 104),Z556⟩,⟨Z1413,Z5178,Z1413,Z1413⟩,⟨Z2236,Z5994,Z2236,Z2236⟩,⟨(R u113 Z2927 113),Z6994,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3279 64),(R (R Z7320 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z922,(R (R Z4458 u60 60) u124 124),Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5451 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2421 109),(R (R Z6460 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z3531,Z7554,Z244⟩,⟨(R u93 Z1070 93),(R (R Z4699 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1931,Z5636,Z1931,Z1931⟩,⟨(R u49 Z2590 49),(R (R Z6752 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3767,Z7693,(R (R Z379 u16 16) u24 24)⟩,⟨Z1328,Z5059,Z1328,Z1328⟩,⟨Z2156,(R (R (R Z5771 u60 60) u100 100) u124 124),Z2156,Z2156⟩,⟨Z2786,Z6853,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z581 12),(R Z4152 u100 100),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),Z5241,(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u12 Z2260 12),(R (R Z6056 u24 24) u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2989,Z7082,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3341,Z7349,(R u65 Z70 65)⟩,⟨Z960,(R Z4540 u96 96),Z960,Z960⟩,⟨Z1756,(R (R Z5500 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2499 49),Z6496,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z286,Z3615,(R Z7608 u104 104),Z286⟩,⟨Z1140,(R (R Z4722 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1967,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1967,Z1967⟩,⟨(R Z2650 u60 60),Z6793,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z459,Z3848,Z7716,Z459⟩,⟨Z1356,Z5106,Z1356,Z1356⟩,⟨Z2178,(R (R Z5840 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2822,Z6887,Z2822,Z2822⟩⟩,⟨⟨(R Z693 u16 16),(R Z4214 u100 100),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R (R Z6186 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3022 u60 60),Z7139,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,Z7490,(R u65 Z117 65)⟩,⟨Z988,(R (R (R Z4578 u60 60) u100 100) u124 124),Z988,Z988⟩,⟨Z1820,(R (R (R Z5548 u60 60) u100 100) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2521 113),Z6544,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z305,Z3653,(R (R Z7645 u24 24) u88 88),Z305⟩,⟨Z1190,(R (R Z4781 u60 60) u124 124),Z1190,Z1190⟩,⟨(R (R u103 Z2025 103) u104 104),Z5701,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u113 Z2708 113),Z6815,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3881,Z7751,(R Z508 u76 76)⟩,⟨Z1392,(R Z5144 u96 96),Z1392,Z1392⟩,⟨Z2212,(R (R Z5863 u60 60) u124 124),Z2212,Z2212⟩,⟨(R u64 Z2848 64),Z6957,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4270 u96 96),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1506 29),Z5347,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z6256,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7231 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3258 u128 128),Z7260,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4366,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z5412 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),(R Z6418 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3493,Z7516,(R (R Z189 u76 76) u100 100)⟩,⟨Z1031,Z4667,Z1031,Z1031⟩,⟨Z1840,(R Z5599 u96 96),Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z6656,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3724,(R (R Z7673 u24 24) u88 88),(R u103 Z344 103)⟩,⟨(R u93 Z1299 93),(R (R (R Z4856 u60 60) u96 96) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2773,(R Z6840 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R Z560 u76 76),Z4046,(R Z7809 u104 104),(R Z560 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z5184 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2240,Z6004,Z2240,Z2240⟩,⟨Z2942,Z7002,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,(R (R Z7333 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z926,(R Z4474 u100 100),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5460 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,(R (R Z6468 u24 24) u88 88),Z2435,Z2435⟩⟩,⟨⟨Z255,Z3564,(R (R (R Z7570 u24 24) u88 88) u104 104),Z255⟩,⟨(R u93 Z1083 93),Z4707,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R (R Z5644 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u113 Z2604 113),(R Z6756 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3795,Z7698,(R u80 Z390 80)⟩,⟨Z1342,(R (R Z5070 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2160,(R (R (R Z5783 u60 60) u100 100) u124 124),Z2160,Z2160⟩,⟨Z2805,(R Z6858 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4163,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1472 29),Z5253,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z6070 u104 104),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R Z2993 u124 124),Z7086,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,Z7355,(R u1 Z89 1)⟩,⟨Z969,(R (R (R Z4544 u60 60) u96 96) u124 124),Z969,Z969⟩,⟨(R Z1762 u100 100),(R (R Z5507 u60 60) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2508 113),Z6508,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z290,Z3619,Z7620,Z290⟩,⟨(R Z1145 u88 88),(R (R Z4727 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1972 u104 104),Z5675,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2654 u60 60),Z6800,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u12 Z472 12),Z3854,Z7735,(R u12 Z472 12)⟩,⟨Z1360,(R Z5117 u100 100),Z1360,Z1360⟩,⟨Z2184,(R (R Z5847 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u103 Z2829 103),Z6907,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z708 80),Z4235,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1494 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z6196,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3038,Z7177,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,Z7495,(R u65 Z127 65)⟩,⟨Z993,(R Z4587 u100 100),Z993,Z993⟩,⟨Z1824,Z5566,Z1824,Z1824⟩,⟨(R u49 Z2525 49),Z6560,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z321,Z3660,(R (R Z7649 u24 24) u88 88),Z321⟩,⟨(R Z1195 u88 88),Z4800,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2029 103),(R (R Z5708 u96 96) u100 100),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2720 113),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,(R Z3935 u100 100),(R Z7769 u104 104),Z512⟩,⟨Z1396,(R Z5148 u100 100),Z1396,Z1396⟩,⟨Z2218,(R (R Z5870 u60 60) u124 124),Z2218,Z2218⟩,⟨(R u64 Z2857 64),(R (R Z6973 u24 24) u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z776,Z4286,Z776,Z776⟩,⟨(R u29 Z1510 29),Z5359,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),Z6270,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7239,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3263,Z7272,(R u65 Z29 65)⟩,⟨Z883,(R (R Z4410 u60 60) u124 124),Z883,Z883⟩,⟨(R u93 Z1592 93),Z5425,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2395 45),Z6436,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3500,Z7526,(R u1 Z195 1)⟩,⟨(R Z1038 u88 88),(R (R Z4683 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5607 u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2576 49),Z6721,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z353,Z3741,(R (R Z7678 u24 24) u88 88),Z353⟩,⟨Z1310,(R (R (R Z4865 u60 60) u100 100) u124 124),Z1310,Z1310⟩,⟨(R u109 Z2122 109),(R Z5746 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2777,Z6844,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z567 12),Z4130,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1427 12),(R (R Z5191 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2244,Z6020,Z2244,Z2244⟩,⟨Z2965,(R Z7010 u104 104),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,(R (R Z7337 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z931,(R (R Z4504 u60 60) u124 124),Z931,Z931⟩,⟨Z1712,(R (R (R Z5470 u60 60) u100 100) u124 124),Z1712,Z1712⟩,⟨(R u80 Z2468 80),(R (R Z6476 u24 24) u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z263,Z3575,Z7578,Z263⟩,⟨Z1114,(R (R Z4711 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1946,Z5648,Z1946,Z1946⟩,⟨(R u113 Z2614 113),Z6766,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z429,Z3811,Z7702,Z429⟩,⟨Z1346,Z5081,Z1346,Z1346⟩,⟨Z2166,(R (R Z5799 u60 60) u124 124),Z2166,Z2166⟩,⟨(R Z2812 u39 39),Z6863,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4179 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5264 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6118,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2997,Z7092,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,Z7364,(R u1 Z99 1)⟩,⟨Z979,(R Z4551 u96 96),Z979,Z979⟩,⟨(R Z1788 u39 39),Z5531,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2512 113),Z6522,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z294,Z3639,(R (R Z7636 u24 24) u88 88),Z294⟩,⟨Z1160,Z4752,Z1160,Z1160⟩,⟨(R Z1976 u104 104),Z5687,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2676 u124 124),Z6807,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z492,Z3866,(R Z7741 u104 104),Z492⟩,⟨Z1370,(R (R Z5124 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2188,Z5855,Z2188,Z2188⟩,⟨(R u103 Z2833 103),(R Z6924 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z714,(R (R Z4244 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1498 93),Z5318,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6216,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3044,(R (R Z7203 u24 24) u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z141,Z3455,(R (R Z7501 u24 24) u88 88),Z141⟩,⟨Z1003,Z4603,Z1003,Z1003⟩,⟨Z1828,(R (R Z5574 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2529 49),Z6576,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3679,(R (R Z7654 u24 24) u88 88),Z328⟩,⟨(R Z1199 u88 88),(R (R Z4823 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2044,(R Z5719 u96 96),Z2044,Z2044⟩,⟨Z2749,(R (R Z6825 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z518 12),(R Z4006 u96 96),(R Z7774 u104 104),(R u12 Z518 12)⟩,⟨Z1404,Z5159,Z1404,Z1404⟩,⟨Z2223,Z5964,Z2223,Z2223⟩,⟨(R (R Z2889 u88 88) u104 104),Z6982,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z818 80),Z4318,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z5370 u60 60) u96 96) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),Z6350,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3183,Z7244,Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3206 u128 128),Z7251,(R u1 Z18 1)⟩,⟨(R (R u80 (R Z828 u76 76) 80) u96 96),Z4336,(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R u80 (R Z828 u76 76) 80) u96 96)⟩,⟨(R u29 Z1555 29),(R (R Z5387 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6392,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3463,(R (R Z7506 u24 24) u88 88),(R u12 Z159 12)⟩,⟨Z1018,Z4616,Z1018,Z1018⟩,⟨Z1833,(R (R Z5584 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6596,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z334,Z3708,(R (R (R Z7662 u24 24) u88 88) u104 104),Z334⟩,⟨(R u29 Z1261 29),(R (R Z4835 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2053 u39 39),(R Z5732 u96 96),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2762,(R Z6831 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z551,Z4030,(R Z7797 u104 104),Z551⟩,⟨Z1410,Z5173,Z1410,Z1410⟩,⟨Z2231,Z5988,Z2231,Z2231⟩,⟨(R u49 Z2895 49),Z6990,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3273 64),Z7311,Z35⟩,⟨Z908,(R Z4432 u100 100),Z908,Z908⟩,⟨(R u64 Z1613 64),(R (R Z5440 u60 60) u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u109 Z2412 109),(R (R Z6454 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3527,Z7536,(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),Z4695,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R (R Z5622 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u49 Z2587 49),(R Z6740 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3761,Z7690,(R (R Z374 u16 16) u24 24)⟩,⟨Z1322,(R (R Z4898 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2148,(R Z5752 u96 96),Z2148,Z2148⟩,⟨Z2783,Z6850,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z575 12),(R Z4147 u96 96),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z5232 u60 60) u124 124),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨Z2253,Z6050,Z2253,Z2253⟩,⟨Z2978,(R (R Z7041 u24 24) u88 88),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3335,(R Z7345 u104 104),(R u65 Z67 65)⟩,⟨Z941,(R Z4535 u96 96),Z941,Z941⟩,⟨Z1736,(R (R Z5491 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2492 49),(R (R Z6486 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z281,Z3595,Z7599,Z281⟩,⟨(R Z1121 u24 24),Z4719,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1956,(R Z5656 u96 96),Z1956,Z1956⟩,⟨Z2628,(R Z6771 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R Z7709 u104 104),(R u65 Z447 65)⟩,⟨Z1353,Z5097,Z1353,Z1353⟩,⟨Z2175,(R (R Z5811 u60 60) u124 124),Z2175,Z2175⟩,⟨(R u103 Z2819 103),Z6872,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4207,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),Z5279,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),Z6172,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3018,(R (R (R Z7110 u24 24) u88 88) u104 104),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3399,Z7377,(R u1 Z104 1)⟩,⟨Z984,(R Z4564 u100 100),Z984,Z984⟩,⟨(R u103 Z1810 103),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2517 113),(R Z6540 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z299,Z3649,(R (R Z7641 u24 24) u88 88),Z299⟩,⟨(R Z1172 u24 24),Z4772,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2021 103),Z5696,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2681,Z6812,Z2681,Z2681⟩⟩,⟨⟨Z505,Z3878,(R Z7746 u104 104),Z505⟩,⟨Z1383,(R Z5139 u96 96),Z1383,Z1383⟩,⟨Z2209,(R (R Z5860 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2843,Z6950,Z2843,Z2843⟩⟩,⟨⟨(R Z747 u16 16),Z4254,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),Z5340,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),(R (R Z6248 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3049 u124 124),(R (R Z7228 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R Z7257 u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4358 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5405 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),Z6412,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z173,Z3488,(R (R Z7510 u24 24) u88 88),Z173⟩,⟨Z1025,Z4659,Z1025,Z1025⟩,⟨Z1837,Z5592,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R Z6612 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3718,(R (R Z7667 u24 24) u88 88),(R u103 Z341 103)⟩,⟨(R u93 Z1287 93),(R Z4850 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R Z5737 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2769,Z6836,Z2769,Z2769⟩⟩,⟨⟨Z557,(R (R Z4039 u60 60) u124 124),(R Z7805 u104 104),Z557⟩,⟨Z1414,(R (R Z5180 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2237,Z5996,Z2237,Z2237⟩,⟨(R u113 Z2928 113),Z6995,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3280 64),Z7321,(R u1 Z39 1)⟩,⟨Z923,(R (R Z4459 u60 60) u124 124),Z923,Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5455 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z247,Z3536,(R (R Z7567 u24 24) u88 88),Z247⟩,⟨(R u93 Z1076 93),(R (R Z4700 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1935,Z5637,Z1935,Z1935⟩,⟨(R u49 Z2591 49),Z6753,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z380,Z3773,Z7694,Z380⟩,⟨Z1330,Z5061,Z1330,Z1330⟩,⟨Z2157,(R (R (R Z5776 u60 60) u100 100) u124 124),Z2157,Z2157⟩,⟨Z2787,Z6854,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z585 12),Z4154,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R Z5244 u60 60) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨Z2269,Z6060,Z2269,Z2269⟩,⟨Z2990,(R (R Z7083 u24 24) u88 88),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3351,Z7351,(R u65 Z71 65)⟩,⟨Z962,(R (R (R Z4541 u60 60) u96 96) u124 124),Z962,Z962⟩,⟨(R Z1759 u100 100),Z5502,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2505 49),Z6500,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z287,Z3616,Z7612,Z287⟩,⟨(R Z1142 u88 88),(R (R Z4723 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,(R Z5662 u96 96),Z1968,Z1968⟩,⟨Z2651,(R (R Z6794 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u12 Z460 12),Z3849,Z7719,(R u12 Z460 12)⟩,⟨Z1357,Z5109,Z1357,Z1357⟩,⟨Z2180,Z5842,Z2180,Z2180⟩,⟨(R u103 Z2823 103),(R (R Z6889 u24 24) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4215 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1491 93),Z5298,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),(R (R Z6188 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3023 u60 60),(R Z7147 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,Z7491,(R u65 Z118 65)⟩,⟨Z989,(R (R (R Z4579 u60 60) u100 100) u124 124),Z989,Z989⟩,⟨Z1821,Z5554,Z1821,Z1821⟩,⟨Z2522,Z6546,Z2522,Z2522⟩⟩,⟨⟨Z308,Z3654,(R (R Z7646 u24 24) u88 88),Z308⟩,⟨Z1191,Z4784,Z1191,Z1191⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5702 u60 60) u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2713 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3885,Z7754,(R Z509 u76 76)⟩,⟨Z1393,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1393,Z1393⟩,⟨Z2213,(R (R Z5866 u60 60) u124 124),Z2213,Z2213⟩,⟨(R u64 Z2851 64),(R (R Z6959 u24 24) u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4274 u100 100),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1507 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z6260,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7232 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3259 u128 128),(R Z7265 u104 104),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4378 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z5413,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),(R Z6420 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3495,Z7522,(R (R Z191 u76 76) u100 100)⟩,⟨Z1035,Z4671,Z1035,Z1035⟩,⟨Z1842,(R Z5601 u96 96),Z1842,Z1842⟩,⟨(R u113 Z2558 113),Z6664,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3733,(R (R Z7674 u24 24) u88 88),(R u103 Z345 103)⟩,⟨Z1304,(R Z4858 u96 96),Z1304,Z1304⟩,⟨(R u109 Z2115 109),(R Z5741 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2774,Z6841,Z2774,Z2774⟩⟩,⟨⟨(R Z561 u76 76),Z4047,Z7818,(R Z561 u76 76)⟩,⟨(R u12 Z1421 12),Z5186,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2241,Z6006,Z2241,Z2241⟩,⟨Z2946,Z7003,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,(R (R Z7334 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z927,(R Z4476 u100 100),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u64 Z2441 64),(R (R Z6470 u24 24) u88 88),(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z256,Z3566,(R (R Z7571 u24 24) u88 88),Z256⟩,⟨Z1091,Z4708,Z1091,Z1091⟩,⟨Z1941,Z5645,Z1941,Z1941⟩,⟨(R u113 Z2605 113),Z6757,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3797,Z7699,(R (R Z402 u88 88) u104 104)⟩,⟨Z1343,Z5073,Z1343,Z1343⟩,⟨Z2162,(R (R (R Z5786 u60 60) u100 100) u124 124),Z2162,Z2162⟩,⟨(R Z2808 u39 39),(R Z6859 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4171,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1473 29),Z5254,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6072 u104 104),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R Z2994 u124 124),Z7089,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3375,Z7356,(R u1 Z90 1)⟩,⟨Z970,(R Z4547 u96 96),Z970,Z970⟩,⟨Z1763,(R (R Z5518 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2509 113),Z6510,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z3620,(R (R Z7633 u24 24) u88 88),Z291⟩,⟨Z1146,(R (R Z4728 u60 60) u124 124),Z1146,Z1146⟩,⟨(R Z1973 u104 104),(R (R Z5677 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2661,Z6801,Z2661,Z2661⟩⟩,⟨⟨(R u12 Z475 12),Z3855,Z7736,(R u12 Z475 12)⟩,⟨Z1362,Z5118,Z1362,Z1362⟩,⟨Z2185,(R (R Z5850 u60 60) u124 124),Z2185,Z2185⟩,⟨(R u103 Z2830 103),(R Z6909 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z709 80),Z4239,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1495 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z6200,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3041,Z7178,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,Z7496,(R u65 Z128 65)⟩,⟨Z997,(R Z4588 u100 100),Z997,Z997⟩,⟨Z1825,(R (R Z5569 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u49 Z2526 49),Z6564,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3672,(R (R Z7650 u24 24) u88 88),(R Z322 u39 39)⟩,⟨(R Z1196 u88 88),Z4801,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2041,(R (R (R (R Z5714 u60 60) u96 96) u100 100) u124 124),Z2041,Z2041⟩,⟨Z2731,(R (R Z6822 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u12 Z513 12),Z3979,(R Z7770 u104 104),(R u12 Z513 12)⟩,⟨Z1400,(R Z5150 u100 100),Z1400,Z1400⟩,⟨Z2219,(R (R Z5872 u60 60) u124 124),Z2219,Z2219⟩,⟨Z2867,(R (R (R Z6974 u24 24) u88 88) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z805 80),Z4294,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1531 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6282,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7240 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u64 Z3266 64),Z7278,(R u65 Z30 65)⟩,⟨Z894,(R (R Z4412 u60 60) u124 124),Z894,Z894⟩,⟨(R u93 Z1593 93),(R Z5432 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2398 45),Z6440,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3501,Z7529,(R u1 Z213 1)⟩,⟨Z1039,Z4687,Z1039,Z1039⟩,⟨(R u109 Z1905 109),(R Z5610 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2577 49),Z6722,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z354,Z3756,(R (R Z7680 u24 24) u88 88),Z354⟩,⟨Z1311,(R (R Z4873 u60 60) u124 124),Z1311,Z1311⟩,⟨(R u109 Z2128 109),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2778,Z6845,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z568 12),Z4131,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1430 12),(R (R Z5205 u60 60) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u12 Z2246 12),Z6024,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2966,(R Z7011 u104 104),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,(R (R Z7339 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z932,Z4510,Z932,Z932⟩,⟨Z1723,Z5474,Z1723,Z1723⟩,⟨(R u80 Z2474 80),(R (R Z6478 u24 24) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z267,Z3582,(R Z7580 u104 104),Z267⟩,⟨(R Z1116 u24 24),(R (R Z4712 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1947,(R (R Z5650 u60 60) u124 124),Z1947,Z1947⟩,⟨(R u113 Z2615 113),(R (R Z6767 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3818,Z7703,(R u65 Z434 65)⟩,⟨Z1347,Z5084,Z1347,Z1347⟩,⟨Z2170,(R (R Z5804 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2815,Z6864,Z2815,Z2815⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4180 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1483 29),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2300 45),(R (R Z6122 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2998 u124 124),Z7093,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3390,Z7365,(R u1 Z100 1)⟩,⟨Z980,(R Z4552 u96 96),Z980,Z980⟩,⟨Z1789,(R (R Z5532 u96 96) u100 100),Z1789,Z1789⟩,⟨(R u113 Z2513 113),Z6524,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z295,Z3641,(R (R Z7637 u24 24) u88 88),Z295⟩,⟨Z1167,Z4755,Z1167,Z1167⟩,⟨(R u103 Z2015 103),(R (R Z5690 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2677 u100 100),Z6808,(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨Z495,Z3868,(R Z7742 u104 104),Z495⟩,⟨Z1374,Z5132,Z1374,Z1374⟩,⟨Z2189,Z5856,Z2189,Z2189⟩,⟨Z2835,Z6946,Z2835,Z2835⟩⟩,⟨⟨Z722,Z4247,Z722,Z722⟩,⟨(R u93 Z1499 93),Z5323,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6224,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,Z7205,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3456,(R (R Z7502 u24 24) u88 88),(R u12 Z146 12)⟩,⟨Z1004,Z4608,Z1004,Z1004⟩,⟨Z1829,Z5576,Z1829,Z1829⟩,⟨(R u49 Z2530 49),Z6578,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z329,Z3689,(R (R Z7655 u24 24) u88 88),Z329⟩,⟨Z1200,Z4825,Z1200,Z1200⟩,⟨Z2045,(R Z5721 u96 96),Z2045,Z2045⟩,⟨Z2750,(R (R Z6826 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z519 12),(R Z4007 u96 96),Z7776,(R u12 Z519 12)⟩,⟨Z1406,Z5160,Z1406,Z1406⟩,⟨Z2224,Z5976,Z2224,Z2224⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6983,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R u80 (R Z824 u76 76) 80) u96 96),(R Z4326 u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96)⟩,⟨(R u93 Z1535 93),(R Z5373 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),(R (R Z6354 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3201,Z7245,Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3207 u128 128),Z7252,(R u65 Z19 65)⟩,⟨(R (R u80 (R Z829 u76 76) 80) u96 96),Z4343,(R (R u80 (R Z829 u76 76) 80) u96 96),(R (R u80 (R Z829 u76 76) 80) u96 96)⟩,⟨(R u29 Z1556 29),Z5388,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),(R (R Z6402 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z160,Z3464,(R (R Z7507 u24 24) u88 88),Z160⟩,⟨Z1019,Z4618,Z1019,Z1019⟩,⟨Z1834,(R (R Z5585 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2551 113),(R Z6604 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3710,(R (R (R Z7663 u24 24) u88 88) u104 104),(R u103 Z335 103)⟩,⟨Z1278,(R Z4839 u100 100),Z1278,Z1278⟩,⟨(R Z2054 u39 39),(R Z5733 u96 96),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2763,Z6832,Z2763,Z2763⟩⟩,⟨⟨Z554,Z4031,(R Z7798 u104 104),Z554⟩,⟨Z1411,Z5174,Z1411,Z1411⟩,⟨Z2232,Z5990,Z2232,Z2232⟩,⟨(R u49 Z2902 49),Z6992,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3274 64),Z7314,(R u1 Z36 1)⟩,⟨Z920,Z4442,Z920,Z920⟩,⟨(R u64 Z1619 64),Z5441,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6456 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3528,Z7546,(R u65 Z233 65)⟩,⟨(R u29 Z1050 29),Z4696,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1925,Z5623,Z1925,Z1925⟩,⟨(R u49 Z2588 49),Z6743,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3762,Z7691,(R (R Z377 u16 16) u24 24)⟩,⟨Z1323,(R (R Z4901 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2150,(R Z5757 u100 100),Z2150,Z2150⟩,⟨Z2784,Z6851,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z579 12),(R Z4150 u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5236 u96 96),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u12 Z2255 12),Z6052,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2979,Z7054,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,Z7346,(R u65 Z68 65)⟩,⟨Z958,(R Z4538 u96 96),Z958,Z958⟩,⟨Z1737,Z5492,Z1737,Z1737⟩,⟨(R u49 Z2495 49),(R (R Z6488 u24 24) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z282,Z3613,(R Z7606 u104 104),Z282⟩,⟨Z1127,Z4720,Z1127,Z1127⟩,⟨Z1957,(R Z5657 u96 96),Z1957,Z1957⟩,⟨Z2647,Z6772,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z452 65),Z3842,(R Z7710 u104 104),(R u65 Z452 65)⟩,⟨Z1354,(R (R Z5099 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2176,(R (R Z5814 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2820,Z6874,Z2820,Z2820⟩⟩,⟨⟨Z671,(R Z4210 u96 96),Z671,Z671⟩,⟨(R u93 Z1488 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),Z6180,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3020 u60 60),(R (R Z7111 u24 24) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3405,Z7383,(R u65 Z115 65)⟩,⟨Z985,(R Z4568 u100 100),Z985,Z985⟩,⟨(R Z1815 u100 100),(R Z5541 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2518 113),Z6541,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3651,(R (R Z7643 u24 24) u88 88),Z300⟩,⟨(R Z1173 u24 24),(R Z4774 u100 100),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2022 103),Z5697,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2682 49),Z6813,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3879,Z7748,(R Z506 u76 76)⟩,⟨Z1388,(R Z5141 u96 96),Z1388,Z1388⟩,⟨Z2210,(R (R Z5861 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u64 Z2845 64),Z6953,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4258,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1504 29),(R Z5341 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z6251,Z2329,Z2329⟩,⟨(R Z3050 u124 124),(R (R Z7229 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3216 64),Z7258,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4359 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z5409 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2365 109),Z6414,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z179,Z3489,Z7512,Z179⟩,⟨Z1029,(R (R Z4662 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1838,(R (R Z5595 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2555 113),(R Z6620 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3719,(R (R Z7668 u24 24) u88 88),(R u103 Z342 103)⟩,⟨(R u93 Z1292 93),(R Z4852 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2095 45),(R Z5738 u96 96),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2771,Z6837,Z2771,Z2771⟩⟩,⟨⟨Z558,(R (R Z4040 u60 60) u124 124),(R Z7806 u104 104),Z558⟩,⟨(R u12 Z1416 12),Z5181,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2238,(R Z5998 u104 104),Z2238,Z2238⟩,⟨(R u113 Z2933 113),Z6996,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3284 64),Z7323,(R u1 Z40 1)⟩,⟨Z924,(R Z4470 u96 96),Z924,Z924⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5457 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z250,Z3540,(R (R Z7568 u24 24) u88 88),Z250⟩,⟨(R u93 Z1077 93),Z4703,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R (R Z5640 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u113 Z2602 113),Z6754,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3793,Z7695,(R u80 Z381 80)⟩,⟨Z1335,Z5067,Z1335,Z1335⟩,⟨Z2158,(R Z5778 u100 100),Z2158,Z2158⟩,⟨Z2796,(R Z6856 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4155,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1469 29),(R Z5247 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6062,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2991,Z7084,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z87,Z3352,Z7353,Z87⟩,⟨Z967,(R (R (R Z4542 u60 60) u96 96) u124 124),Z967,Z967⟩,⟨(R Z1760 u100 100),(R (R Z5503 u60 60) u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2506 113),(R Z6503 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z288,Z3617,Z7618,Z288⟩,⟨(R Z1143 u88 88),(R (R Z4724 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,(R (R (R Z5669 u60 60) u100 100) u124 124),Z1969,Z1969⟩,⟨(R Z2652 u60 60),Z6795,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u12 Z470 12),Z3852,(R Z7733 u104 104),(R u12 Z470 12)⟩,⟨Z1358,(R (R Z5112 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2182,(R (R Z5844 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u103 Z2827 103),(R (R Z6905 u24 24) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4216 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z6190,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3024 u60 60),Z7158,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3436,Z7492,(R u65 Z125 65)⟩,⟨Z991,(R (R (R Z4580 u60 60) u100 100) u124 124),Z991,Z991⟩,⟨Z1822,(R (R Z5556 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2523 49),Z6548,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z314,Z3656,(R (R Z7647 u24 24) u88 88),Z314⟩,⟨Z1192,Z4786,Z1192,Z1192⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5705 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2714 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z510,Z3888,Z7756,Z510⟩,⟨Z1394,(R Z5146 u96 96),Z1394,Z1394⟩,⟨Z2214,(R (R Z5867 u60 60) u124 124),Z2214,Z2214⟩,⟨Z2852,(R (R Z6971 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z758 80),(R Z4276 u100 100),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1508 29),(R Z5352 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),(R Z6262 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7233 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3260 u128 128),(R Z7266 u104 104),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4379 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),Z6432,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3496,Z7524,(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1036 u88 88),Z4679,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1843,(R Z5602 u96 96),Z1843,Z1843⟩,⟨Z2574,(R (R Z6719 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u103 Z346 103),Z3735,(R (R Z7675 u24 24) u88 88),(R u103 Z346 103)⟩,⟨Z1307,(R Z4859 u100 100),Z1307,Z1307⟩,⟨(R u109 Z2116 109),(R Z5742 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2775,Z6842,Z2775,Z2775⟩⟩,⟨⟨(R Z562 u76 76),Z4123,Z7833,(R Z562 u76 76)⟩,⟨Z1424,(R (R Z5187 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨Z2953,Z7004,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,(R (R (R Z7335 u24 24) u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z929,(R (R Z4502 u60 60) u124 124),Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5463 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 Z2452 64),(R (R Z6472 u24 24) u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z261,Z3570,(R (R Z7572 u24 24) u88 88),Z261⟩,⟨Z1095,(R (R Z4709 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1943,Z5646,Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z6758,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z406,Z3799,Z7700,Z406⟩,⟨Z1344,Z5075,Z1344,Z1344⟩,⟨Z2164,(R (R (R Z5787 u60 60) u100 100) u124 124),Z2164,Z2164⟩,⟨(R Z2810 u39 39),(R Z6860 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4175,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z6080,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2995 u124 124),Z7090,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,Z7357,(R u1 Z91 1)⟩,⟨Z971,(R Z4548 u96 96),Z971,Z971⟩,⟨Z1765,Z5527,Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z6512,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z3632,(R (R Z7634 u24 24) u88 88),Z292⟩,⟨(R Z1147 u88 88),Z4731,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1974 u104 104),Z5678,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2667,Z6803,Z2667,Z2667⟩⟩,⟨⟨Z478,Z3857,Z7738,Z478⟩,⟨Z1368,Z5120,Z1368,Z1368⟩,⟨Z2186,(R (R Z5851 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2831,(R (R Z6920 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4242 u60 60) u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1496 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),(R Z6202 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3042,(R Z7180 u104 104),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,Z7498,(R u65 Z129 65)⟩,⟨Z998,Z4594,Z998,Z998⟩,⟨Z1826,Z5570,Z1826,Z1826⟩,⟨(R u49 Z2527 49),(R Z6570 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3674,(R (R (R Z7652 u24 24) u88 88) u104 104),(R Z323 u39 39)⟩,⟨(R Z1197 u88 88),(R (R Z4810 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2042,(R (R Z5716 u96 96) u100 100),Z2042,Z2042⟩,⟨Z2734,(R (R Z6823 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z515 12),Z3986,(R Z7771 u104 104),(R u12 Z515 12)⟩,⟨Z1401,(R (R (R Z5154 u60 60) u100 100) u124 124),Z1401,Z1401⟩,⟨Z2220,Z5954,Z2220,Z2220⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z6975 u24 24) u88 88),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4302 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1532 93),(R Z5368 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z6284,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,Z7241,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3267 64),Z7307,(R u65 Z31 65)⟩,⟨Z900,Z4418,Z900,Z900⟩,⟨(R u93 Z1594 93),Z5434,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2409 109),Z6444,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3503,Z7532,(R u65 Z221 65)⟩,⟨(R Z1040 u88 88),Z4691,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1906 109),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),(R Z6723 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z357,Z3758,(R (R Z7685 u24 24) u88 88),Z357⟩,⟨Z1315,(R (R Z4886 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2133,(R Z5748 u96 96),Z2133,Z2133⟩,⟨Z2780,Z6846,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z569 12),Z4138,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1435 u60 60),(R (R Z5219 u60 60) u124 124),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2247,Z6030,Z2247,Z2247⟩,⟨(R Z2969 u60 60),Z7016,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,(R (R Z7341 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z933,(R (R Z4516 u96 96) u100 100),Z933,Z933⟩,⟨Z1725,Z5475,Z1725,Z1725⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6480 u24 24) u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z270,Z3589,Z7582,Z270⟩,⟨(R Z1117 u24 24),Z4715,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1948,(R (R Z5651 u60 60) u124 124),Z1948,Z1948⟩,⟨(R u113 Z2616 113),Z6768,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3821,(R Z7705 u104 104),(R u65 Z440 65)⟩,⟨Z1348,(R (R Z5085 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2171,Z5806,Z2171,Z2171⟩,⟨(R u103 Z2816 103),Z6866,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4183,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5267 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),(R (R Z6124 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,(R (R Z7095 u24 24) u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3393,(R Z7370 u104 104),(R u1 Z101 1)⟩,⟨Z981,(R Z4553 u100 100),Z981,Z981⟩,⟨(R Z1791 u39 39),(R Z5536 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2514 113),Z6528,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z296,Z3642,(R (R Z7638 u24 24) u88 88),Z296⟩,⟨(R Z1169 u24 24),Z4756,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2016 103),Z5693,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6809,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z502,Z3873,(R Z7743 u104 104),Z502⟩,⟨Z1380,Z5133,Z1380,Z1380⟩,⟨Z2197,(R (R Z5857 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2840,(R (R Z6947 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z724,Z4250,Z724,Z724⟩,⟨Z1500,(R (R Z5324 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6228,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3046 u124 124),Z7216,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3458,(R (R Z7503 u24 24) u88 88),(R u12 Z149 12)⟩,⟨Z1005,(R (R Z4610 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1830,(R (R Z5578 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u49 Z2531 49),Z6580,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3691,(R (R Z7657 u24 24) u88 88),(R u103 Z330 103)⟩,⟨Z1254,(R Z4827 u96 96),Z1254,Z1254⟩,⟨Z2046,(R (R (R Z5722 u60 60) u96 96) u124 124),Z2046,Z2046⟩,⟨Z2753,(R (R Z6827 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u12 Z522 12),(R Z4011 u100 100),Z7779,(R u12 Z522 12)⟩,⟨Z1407,(R (R Z5162 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2225,Z5980,Z2225,Z2225⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6984 u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R Z4330 u100 100),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1536 93),(R Z5378 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3202,Z7248,Z3202,Z3202⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37870 ok37870)
